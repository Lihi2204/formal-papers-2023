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

public import Papers.arxiv_2303_07302.SmallBlocksDiagData0
public import Papers.arxiv_2303_07302.SmallBlocksDiagData1
public import Papers.arxiv_2303_07302.SmallBlocksP1Engine

/-!
# Shared Configuration for the `grid2x4DiagPair` Problem 1 Certificate

Defines the unpermutation map `diagUnperm`, engine configuration `diagCfg`, and slice dispatcher
`diagSlice` shared by the parallel slice-verification modules `SmallBlocksDiagS0`–`S3`.
-/

public section

namespace Papers.arxiv_2303_07302

/-- Row unpermutation mapping the split-canonical vertex ordering back to `grid2x4DiagPair`. -/
@[expose] def diagUnperm (m : M8) : M8 :=
  ⟨m.r4, m.r5, m.r0, m.r1, m.r6, m.r7, m.r2, m.r3⟩

/-- Problem 1 kernel-verifier configuration for `grid2x4DiagPair` (`dFull = 6`, `dShort = 4`,
`useAut = true`). -/
@[expose] def diagCfg : P1Cfg where
  opRow := diagOpRow
  numOps := diagNumOps
  opBase := 2048
  dShort := 4
  dFull := 6
  mainBase := 0x20000000000000
  mainSentinel := 0x10000000000000
  mainPerWord := 6
  expBase := 0x40000000000000000
  expPerWord := 5
  useAut := true
  unperm := diagUnperm

/-- Dispatch witness slice `s ∈ {0, …, 31}` for `grid2x4DiagPair`. -/
@[expose] def diagSlice (s : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) :=
  if s < 8 then diagSliceData0 s
  else diagSliceData1 s

end Papers.arxiv_2303_07302

end
