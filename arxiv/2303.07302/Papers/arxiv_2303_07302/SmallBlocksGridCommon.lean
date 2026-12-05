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

public import Papers.arxiv_2303_07302.SmallBlocksGridData0
public import Papers.arxiv_2303_07302.SmallBlocksGridData1
public import Papers.arxiv_2303_07302.SmallBlocksGridData2
public import Papers.arxiv_2303_07302.SmallBlocksP1Engine

/-!
# Shared Configuration for the `grid2x4Pair` Problem 1 Certificate

Defines the unpermutation map `gridUnperm`, engine configuration `gridCfg`, and slice dispatcher
`gridSlice` shared by the parallel slice-verification modules `SmallBlocksGridS0`–`S3`.
-/

public section

namespace Papers.arxiv_2303_07302

/-- Row unpermutation mapping the split-canonical vertex ordering back to `grid2x4Pair`. -/
@[expose] def gridUnperm (m : M8) : M8 :=
  ⟨m.r0, m.r4, m.r5, m.r1, m.r2, m.r6, m.r7, m.r3⟩

/-- Problem 1 kernel-verifier configuration for `grid2x4Pair` (`dFull = 7`, `dShort = 5`,
`useAut = false`). -/
@[expose] def gridCfg : P1Cfg where
  opRow := gridOpRow
  numOps := gridNumOps
  opBase := 512
  dShort := 5
  dFull := 7
  mainBase := 0x40000000000000
  mainSentinel := 0x20000000000000
  mainPerWord := 6
  expBase := 0x8000000000000000
  expPerWord := 5
  useAut := false
  unperm := gridUnperm

/-- Dispatch witness slice `s ∈ {0, …, 31}` for `grid2x4Pair`. -/
@[expose] def gridSlice (s : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) :=
  if s < 9 then gridSliceData0 s
  else if s < 22 then gridSliceData1 s
  else gridSliceData2 s

end Papers.arxiv_2303_07302

end
