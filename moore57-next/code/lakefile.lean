import Lake
open Lake DSL

package RamseyC4K3

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib Results where
  roots := #[`RamseyC4K3_MooreDefs, `RamseyC4K3_LowerPlane, `RamseyC4K3_LowerField, `RamseyC4K3_Local, `RamseyC4K3_Defs, `RamseyC4K3_MooreHoffmanSingletonTheorem, `RamseyC4K3_MooreSmall, `RamseyC4K3_K4Base, `RamseyC4K3_MooreHyp, `RamseyC4K3_UpperRegular, `Cut, `RamseyC4K3_LowerCount, `RamseyPolarStrip, `RamseyC4K3_K4Upper, `RamseyC4K3_MooreLower, `RamseyC4K3_MooreUpperTwo, `RamseyC4K3_MooreDegrees, `RamseyC4K3_UpperHarborthMengersen, `RamseyNearBounds, `BaerMoore, `BaerLower, `RamseyC4K3_KmnBase, `RamseyC4K3_MooreTypes, `RamseyC4K3_Sharp, `RamseyNearTriangles, `BaerUniform, `RamseyC4K3_KmnUpper, `RamseyC4K3_MooreNoC, `RamseyExcessOne, `RamseyC4K3_Main, `BaerUpper, `RamseyNearHigh, `RamseyC4K3_MooreExtend, `RamseyExcessBounds, `SharpBasics, `RamseyNearFar, `RamseyC4K3_MooreMain, `SharpStep, `RamseyNearComplete, `RamseyC4K3_MooreUnconditional, `RamseySecondMoore, `RamseyC4K3_MooreValues, `RamseyC4K3_Values, `RamseyC4K3_Graph, `RamseyEndpoint, `BaerExact, `RamseyC4K3_K4Main, `RamseySecondGraph, `MooreCover, `BaerPair, `RamseyNewFamily, `SharpEnd, `BaerBoth, `SharpE, `MooreFive, `MooreResults, `MooreLower, `OddCount, `Cross, `OddStar, `OddBudget, `OddDescent, `OddResults, `DoubleCount, `ElevenTools, `ElevenStep, `Eleven, `TenTests, `ThirteenTools, `Thirteen, `Results, `RigidMoments, `RigidPacking, `RigidMatching, `RigidWitness, `RigidThirteen, `Full, `RigidMultiplicity]
