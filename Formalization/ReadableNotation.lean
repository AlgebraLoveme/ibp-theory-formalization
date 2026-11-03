module
public import Mathlib

public section

-- Export-only shared notation; exact expansions, no mathematical declarations.
namespace ReadableNotation

namespace boxCenter
scoped notation:max "boxCenter(" value ")" => value.2.2.1.1
end boxCenter

namespace boxCenterRadius
scoped notation:max "boxCenterRadius(" value ")" => value.2.2.1
end boxCenterRadius

namespace boxEndpoints
scoped notation:max "boxEndpoints(" value ")" => value.2.1
end boxEndpoints

namespace boxRadius
scoped notation:max "boxRadius(" value ")" => value.2.2.1.2
end boxRadius

namespace encodedCenter
scoped notation:max "encodedCenter(" value ")" => value.1
scoped notation:max "encodedRadius(" value ")" => value.2
end encodedCenter

namespace gaussianWeightConditions
scoped notation:max "gaussianWeightConditions(" value ")" => value.1
end gaussianWeightConditions

namespace modelParameters
scoped notation:max "modelParameters(" value ")" => value.2
scoped notation:max "trainingSample(" value ")" => value.1
end modelParameters

namespace networkEndpoints
scoped notation:max "networkEndpoints(" value ")" => value.2.2.2
end networkEndpoints

namespace optimalCoefficients
scoped notation:max "optimalCoefficients(" value ")" => value.2.1
end optimalCoefficients

namespace optimalLower
scoped notation:max "optimalLower(" value ")" => value.1.1
scoped notation:max "optimalUpper(" value ")" => value.1.2
scoped notation:max "sequentialLower(" value ")" => value.2.1
scoped notation:max "sequentialUpper(" value ")" => value.2.2
end optimalLower

namespace optimalRadius
scoped notation:max "optimalRadius(" value ")" => value.1
scoped notation:max "sequentialRadius(" value ")" => value.2
end optimalRadius

namespace radiusRates
scoped notation:max "radiusRates(" value ")" => value.2.2.2.1
end radiusRates

namespace sampleInput
scoped notation:max "sampleInput(" value ")" => value.1
scoped notation:max "sampleLabel(" value ")" => value.2
end sampleInput

namespace sequentialCoefficients
scoped notation:max "sequentialCoefficients(" value ")" => value.2.2.1
end sequentialCoefficients

namespace weightColumn
scoped notation:max "weightColumn(" value ")" => value.2.2
scoped notation:max "weightRow(" value ")" => value.2.1
end weightColumn

namespace weightLayer
scoped notation:max "weightLayer(" value ")" => value.1
end weightLayer

end ReadableNotation
