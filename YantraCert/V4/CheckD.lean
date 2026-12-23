module

import YantraCert.V4.CheckK  -- build order (memory): after CheckK, not beside it
public import YantraCert.V4.DataD

@[expose] public section

namespace YantraCert.V4

theorem checkD : KCheck FeD SeD dataD := by decide +kernel

end YantraCert.V4
