"""Run the Lean reference command after building the documented local modules."""
import os
import sys
from check_export import ENV, LEAN_BIN, WORK

if __name__=="__main__":
    os.chdir(WORK)
    os.execve(LEAN_BIN/"lean",["lean","-j1","--run","MillerReference.lean",*sys.argv[1:]],ENV)
