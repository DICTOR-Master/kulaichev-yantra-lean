module

import YantraCert.Other.Main  -- build order (memory): the V4 checks after the earlier certificates
public import YantraCert.V4.DataK

@[expose] public section

namespace YantraCert.V4

theorem checkK : KCheck FeK SeK dataK := by decide +kernel

end YantraCert.V4
