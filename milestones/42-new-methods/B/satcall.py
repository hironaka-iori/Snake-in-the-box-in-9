"""External CaDiCaL call with a hard time limit (pysat's interrupt cannot fire while the
solver holds the GIL).  sat_call(clauses, nvars, tl) -> ('SAT', set_of_true_vars) | ('UNSAT', None) | ('TIMEOUT', None)"""
import subprocess, tempfile, os

def sat_call(clauses, nvars, tl, tmpdir=None):
    fd, path = tempfile.mkstemp(suffix=".cnf", dir=tmpdir)
    with os.fdopen(fd, "w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        f.write("".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    try:
        p = subprocess.run(["cadical", "-q", "-t", str(max(1, int(tl))), path],
                           capture_output=True, text=True)
    finally:
        os.unlink(path)
    if p.returncode == 10:
        tv = set()
        for line in p.stdout.splitlines():
            if line.startswith("v"):
                tv.update(int(x) for x in line.split()[1:] if int(x) > 0)
        return "SAT", tv
    if p.returncode == 20:
        return "UNSAT", None
    return "TIMEOUT", None
