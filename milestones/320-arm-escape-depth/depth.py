"""Continue the complete arm move enumeration at a lower length floor."""
from pathlib import Path
import subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent;PREV=HERE.parent/'319-regrowing-reconstructed-arms'
sys.path.insert(0,str(PREV))
import regrow
regrow.HERE=HERE
if __name__=='__main__':
    # The earlier driver looks up its native source beside itself. Use the
    # published source verbatim while preserving the new output directory.
    original=subprocess.run
    def invoke(cmd,*args,**kwargs):
        return original([PREV/'Regrow.cs' if Path(arg)==HERE/'Regrow.cs' else arg for arg in cmd],*args,**kwargs)
    subprocess.run=invoke
    regrow.main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
