import ctypes, sys, runpy
lib=ctypes.CDLL(None)
if sys.platform=='darwin':
    if lib.pthread_set_qos_class_self_np(9,0)!=0: raise RuntimeError("background QoS unavailable")
    assert lib.qos_class_self()==9
sys.argv.pop(0)
runpy.run_path(sys.argv[0],run_name='__main__')
