"""Run a guarded calculation with the Windows memory limit inherited by its children."""
from pathlib import Path
from ctypes import wintypes
import ctypes
import runpy
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'work/keep96'))
import worker

# A guard interruption must close the checker and SAT solver as well as this launcher.
worker.memory_limit(256)
kernel=ctypes.WinDLL('kernel32',use_last_error=True)
assert ctypes.sizeof(ctypes.c_void_p)==8
info=ctypes.create_string_buffer(144)  # JOBOBJECT_EXTENDED_LIMIT_INFORMATION on Win64
used=wintypes.DWORD()
job=wintypes.HANDLE(worker._job)
extended_information=9
if not kernel.QueryInformationJobObject(job,extended_information,info,len(info),ctypes.byref(used)):
    raise ctypes.WinError(ctypes.get_last_error())
# JOBOBJECT_BASIC_LIMIT_INFORMATION starts with two LARGE_INTEGER fields.
flags=wintypes.DWORD.from_buffer(info,2*ctypes.sizeof(ctypes.c_int64))
assert flags.value & 0x100
flags.value |= 0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
if not kernel.SetInformationJobObject(job,extended_information,info,used):
    raise ctypes.WinError(ctypes.get_last_error())
sys.path.pop(0)
sys.argv=sys.argv[1:]
runpy.run_path(str(HERE/(sys.argv[0]+'.py')),run_name='__main__')
