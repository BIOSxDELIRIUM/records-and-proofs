import Lake
open Lake DSL

package RamseyC4K3

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib RamseyC4K3 where
  roots := #[`RamseyC4K3,
    `RamseyC4K3_Defs,
    `RamseyC4K3_Graph,
    `RamseyC4K3_K4Base,
    `RamseyC4K3_K4Main,
    `RamseyC4K3_K4Three,
    `RamseyC4K3_K4Upper,
    `RamseyC4K3_K4FBase,
    `RamseyC4K3_K4FHigh,
    `RamseyC4K3_K4FHighSum,
    `RamseyC4K3_K4FHoffmanSingleton,
    `RamseyC4K3_K4FLow,
    `RamseyC4K3_K4FMain,
    `RamseyC4K3_KmnBase,
    `RamseyC4K3_KmnMain,
    `RamseyC4K3_KmnUpper,
    `RamseyC4K3_Local,
    `RamseyC4K3_LowerCount,
    `RamseyC4K3_LowerField,
    `RamseyC4K3_LowerPlane,
    `RamseyC4K3_Main,
    `RamseyC4K3_MooreDefs,
    `RamseyC4K3_MooreDegrees,
    `RamseyC4K3_MooreExtend,
    `RamseyC4K3_MooreHoffmanSingletonTheorem,
    `RamseyC4K3_MooreHyp,
    `RamseyC4K3_MooreLower,
    `RamseyC4K3_MooreMain,
    `RamseyC4K3_MooreNoC,
    `RamseyC4K3_MooreSmall,
    `RamseyC4K3_MooreTypes,
    `RamseyC4K3_MooreUnconditional,
    `RamseyC4K3_MooreUpperTwo,
    `RamseyC4K3_MooreValues,
    `RamseyC4K3_Sharp,
    `RamseyC4K3_UpperHarborthMengersen,
    `RamseyC4K3_UpperRegular,
    `RamseyC4K3_Values]
