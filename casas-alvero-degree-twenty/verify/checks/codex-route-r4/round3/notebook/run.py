import os,sys,ctypes
lib=ctypes.CDLL(None)
assert lib.pthread_set_qos_class_self_np(9,0)==0 and lib.qos_class_self()==9
assert os.getpriority(os.PRIO_PROCESS,0)>=10
os.execvp(sys.argv[1],sys.argv[1:])
