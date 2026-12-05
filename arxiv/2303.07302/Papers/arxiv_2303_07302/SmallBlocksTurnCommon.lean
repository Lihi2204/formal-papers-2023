module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.SmallBlocksP1Engine
public import Papers.arxiv_2303_07302.SmallBlocksTurnData0
public import Papers.arxiv_2303_07302.SmallBlocksTurnData1
public import Papers.arxiv_2303_07302.SmallBlocksTurnData2

/-!
# Shared Configuration for the `alteredGridDiagTurnPair` Problem 1 Certificate

Defines the unpermutation map `turnUnperm`, engine configuration `turnCfg`, and slice dispatcher
`turnSlice` shared by the parallel slice-verification modules `SmallBlocksTurnS0`–`S3`.
-/

public section

namespace Papers.arxiv_2303_07302

/-- Row unpermutation mapping the split-canonical ordering back to `alteredGridDiagTurnPair`. -/
@[expose] def turnUnperm (m : M8) : M8 :=
  ⟨m.r4, m.r0, m.r5, m.r1, m.r2, m.r6, m.r3, m.r7⟩

/-- Problem 1 kernel-verifier configuration for `alteredGridDiagTurnPair` (`dFull = 6`,
`dShort = 4`, `useAut = false`). -/
@[expose] def turnCfg : P1Cfg where
  opRow := turnOpRow
  numOps := turnNumOps
  opBase := 2048
  dShort := 4
  dFull := 6
  mainBase := 0x20000000000000
  mainSentinel := 0x10000000000000
  mainPerWord := 6
  expBase := 0x40000000000000000
  expPerWord := 5
  useAut := false
  unperm := turnUnperm

/-- Dispatch witness slice `s ∈ {0, …, 31}` for `alteredGridDiagTurnPair`. -/
@[expose] def turnSlice (s : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) :=
  if s < 8 then turnSliceData0 s
  else if s < 22 then turnSliceData1 s
  else turnSliceData2 s

end Papers.arxiv_2303_07302

end
