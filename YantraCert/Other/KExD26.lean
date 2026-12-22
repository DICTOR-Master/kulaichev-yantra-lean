module

public import YantraCert.Other.KEx

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace YantraCert.Deriv.KEx2
open YantraCert YantraCert.Deriv

theorem zQ26 : D26.zdeg 3 = true := by decide +kernel
theorem gQ26 : (ZP.toSP 35 10 3 (ZP.substH PX PY PZn PZd 3 D26)).degOK = true := by decide +kernel
theorem sQ26 : (ZP.toSP 35 10 3 (ZP.substH PX PY PZn PZd 3 D26)).boxSignN QS2 931970882197930148370200682263002636091472 262643955230060507586304061181935470111451 3875877854892039203166388456020499475143969 931970882197930148370200682265201659347024 262643955230060507586304061184134493367003 3875877854892039203166388456022698498399521 = 1 := by decide +kernel

end YantraCert.Deriv.KEx2
