module

public import LinearFiber.Core
public import LinearFiber.Reuse
public import LinearFiber.Cost
public import LinearFiber.Bits
public import LinearFiber.Vertices
public import LinearFiber.Order
public import LinearFiber.Center
public import LinearFiber.Interval
public import LinearFiber.Arithmetic
public import LinearFiber.Inner
public import LinearFiber.Branches
public import LinearFiber.Residue
public import LinearFiber.Density
public import LinearFiber.Partition
public import LinearFiber.Prepare
public import LinearFiber.Padding
public import LinearFiber.Restart
public import LinearFiber.Uniform
public import LinearFiber.TrialCost
public import LinearFiber.Bounded
public import LinearFiber.Witness
public import LinearFiber.Cone
public import LinearFiber.Elimination
public import LinearFiber.Normalize
public import LinearFiber.Prefix
public import LinearFiber.Boundary
public import LinearFiber.Compact
public import LinearFiber.TU
public import LinearFiber.Tree
public import LinearFiber.Lower
public import LinearFiber.Dilation

-- Main theorem: fixed matrix, placed input
public import LinearFiber.Main
public import LinearFiber.TrialTape
public import LinearFiber.SlotFamily
public import LinearFiber.FixedHeader
public import LinearFiber.FixedMain
public import LinearFiber.TrialRewind
public import LinearFiber.RewindMain

-- Signed systems, formulas, random-bit efficiency, repetition
public import LinearFiber.Signed
public import LinearFiber.Presburger
public import LinearFiber.InputEncoding
public import LinearFiber.Fair
public import LinearFiber.FairIntegration
public import LinearFiber.Many
public import LinearFiber.Examples

-- Ordinary binary input
public import LinearFiber.InputConversion
public import LinearFiber.OrdinaryMain
public import LinearFiber.MultiRowInput
public import LinearFiber.AuxInput
public import LinearFiber.BranchInput
public import LinearFiber.MultiTape
public import LinearFiber.SerialTracks
public import LinearFiber.AlignmentBounds
public import LinearFiber.BinaryOutput
public import LinearFiber.OneRowMain

-- Single-program model of the trial stage
public import LinearFiber.UnaryModel
public import LinearFiber.MaskPadding
public import LinearFiber.PaddedReset
public import LinearFiber.DecodedRestart
public import LinearFiber.LeftDecode
public import LinearFiber.FamilyProgram
public import LinearFiber.GroupPadding
public import LinearFiber.MaskStorage
public import LinearFiber.SlotWidths
public import LinearFiber.RestartBound
public import LinearFiber.DecodedFamily
public import LinearFiber.UnalignedGap
public import LinearFiber.AlignedWidths
public import LinearFiber.AlignedPadding
public import LinearFiber.GeneralDecoded

-- Early rejection with restoration
public import LinearFiber.FairReset
public import LinearFiber.ResetSigned
public import LinearFiber.ResetPres
public import LinearFiber.ResetMany
public import LinearFiber.EarlyControl
public import LinearFiber.EarlyRestart
public import LinearFiber.BaselineBound

-- Ordinary input, independent heads and output
public import LinearFiber.OrdinaryFairOutput
public import LinearFiber.SignedBank
public import LinearFiber.PresburgerBank
public import LinearFiber.MergedBank
public import LinearFiber.EndToEndBank

public import LinearFiber.MergedMany
public import LinearFiber.MainCorollary
public import LinearFiber.EffectivePreprocessing
public import LinearFiber.EffectiveTables
public import LinearFiber.EffectiveInput
public import LinearFiber.EffectiveAuxInput
public import LinearFiber.EffectiveCost
public import LinearFiber.EffectiveDecision
public import LinearFiber.EffectiveOutput
public import LinearFiber.EffectiveMain
public import LinearFiber.EffectiveFinal

/-!
# Linear-time exact uniform sampling on integer fibers

Aggregate file of the library. Every module `LinearFiber.*` can also be imported on its own.
Imports are added here once a module has passed `scripts/check.sh`;
`scripts/check.sh --all` fails if a module of the library is missing from this file.
-/
