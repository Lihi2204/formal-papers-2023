module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs

/-!
# Private Information Retrieval, Linear Map Commitments, and Generic Committed PIR

This module formalizes Section 2 (`sec:cpir`), Section 3.1 (`subsec:LMC`), and Section 3.2
(`subsec:generic`) of Quang Cao et al., *"Committed Private Information Retrieval"*
(`arXiv:2302.01733`).

## Main definitions

* `Papers.arxiv_2302_01733.PIRScheme`: $k$-server $n$-dimensional PIR scheme
  (Definition 1, `def:pir`, `main.tex:386-394`), together with `PIRScheme.IsCorrect`
  (Definition 2, `def:correctness1`, `main.tex:399-405`), `PIRScheme.IsPrivate`
  (Definition 3, `main.tex:407-408`), communication costs and download rate
  (Definition 4, `def:comm`, `main.tex:414-434`).
* `Papers.arxiv_2302_01733.LinearPIRScheme`: linear $k$-server $n$-dimensional PIR scheme
  (`main.tex:396`) and its row-wise extension to $m \times n$ databases (`main.tex:630`).
* `Papers.arxiv_2302_01733.BlockPIRScheme`: block PIR scheme retrieving a block of $b$ field
  elements (`main.tex:846-848`), used by the Bitar–El Rouayheb (BE) case study.
* `Papers.arxiv_2302_01733.ComPIRScheme`: $k$-server $m \times n$-dimensional committed PIR
  scheme (Definition 5, `def:cpir`, `main.tex:460-476`), together with `ComPIRScheme.IsCorrect`
  (Definition 6, `def:correctness2`, `main.tex:483-490`), `ComPIRScheme.IsPrivate`
  (Definition 7, `main.tex:492-493`), and the verifiability security experiment
  `ComPIRScheme.verifiabilityExp` (Definition 8, `main.tex:497-516`).
* `Papers.arxiv_2302_01733.LMCScheme`: $n$-dimensional linear map commitment scheme
  (Definition 9, `def:LMC`, `main.tex:534-544`), correctness, and function-binding winning
  predicate (Definition 10, `def:binding`, `main.tex:789-803`).
* `Papers.arxiv_2302_01733.genericComPIR`: generic construction combining an LMC, a linear PIR
  scheme, and a column hash function (`main.tex:618-633`).

## Main results

* `Papers.arxiv_2302_01733.genericComPIR_isCorrect` and
  `Papers.arxiv_2302_01733.genericComPIR_isPrivate`: Lemma 1 (Correctness/Privacy,
  `main.tex:634-640`).
* `Papers.arxiv_2302_01733.genericComPIR_extract_some_ne_dichotomy`: exact event decomposition
  showing that any accepted wrong output $\hat{x}_i \ne x_i$ in `genericComPIR` yields either a
  hash collision $h(\hat{x}_i) = h(x_i)$ or a verified wrong linear combination from a malicious
  server in $B$ (Appendix A, `main.tex:811-814`).
* `Papers.arxiv_2302_01733.not_exists_dotProduct_eq_iff`: algebraic characterization of the
  unsolvable single linear equation condition in Definition 10 (`def:binding`, `main.tex:798`).
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib.Crypto

/-! ### Private Information Retrieval (Section 2.2–2.3) -/

/-- A $k$-server $n$-dimensional PIR scheme over a field `F`
(Definition 1, `def:pir`, `main.tex:386-394`). -/
structure PIRScheme (F : Type*) (k n : ℕ) (Q A Aux : Type*) where
  /-- Randomized client query generator taking a desired index `i : Fin n` and producing `k`
  server queries together with client auxiliary state. -/
  queriesGen : Fin n → PMF ((Fin k → Q) × Aux)
  /-- Deterministic server answer generator mapping database `x` and query `q` to an answer. -/
  answerGen : (Fin n → F) → Q → A
  /-- Deterministic client extraction algorithm recovering `x i` from all `k` server answers
  and the auxiliary state. -/
  extract : Fin n → (Fin k → A) → Aux → F

namespace PIRScheme

variable {F : Type*} {k n : ℕ} {Q A Aux : Type*}

/-- Marginal distribution of the queries sent to a subset `T` of servers when retrieving index
`i` (`main.tex:407-408`). -/
@[expose] noncomputable def queryViewDist (pir : PIRScheme F k n Q A Aux)
    (i : Fin n) (T : Finset (Fin k)) : PMF ((j : T) → Q) :=
  (pir.queriesGen i).map fun qa j ↦ qa.1 j.1

/-- Characterization of `PIRScheme.queryViewDist` as a mapped query distribution. -/
theorem queryViewDist_eq_map (pir : PIRScheme F k n Q A Aux) (i : Fin n) (T : Finset (Fin k)) :
    pir.queryViewDist i T = (pir.queriesGen i).map fun qa j ↦ qa.1 j.1 := rfl

/-- Correctness of a PIR scheme (Definition 2, `def:correctness1`, `main.tex:399-405`):
for every index `i`, database `x`, and supported query/auxiliary output `(q, aux)`, extraction
recovers `x i`. -/
@[expose] def IsCorrect (pir : PIRScheme F k n Q A Aux) : Prop :=
  ∀ (i : Fin n) (x : Fin n → F) (qa : (Fin k → Q) × Aux),
    qa ∈ (pir.queriesGen i).support →
      pir.extract i (fun j ↦ pir.answerGen x (qa.1 j)) qa.2 = x i

/-- Unconditional $t$-privacy of a PIR scheme (Definition 3, `main.tex:407-408`):
for any two indices `i, i'` and any proper coalition `T ⊂ [k]` of size at most `t`, the joint
distribution of queries received by `T` is identical. -/
@[expose] def IsPrivate (pir : PIRScheme F k n Q A Aux) (t : ℕ) : Prop :=
  ∀ (i i' : Fin n) (T : Finset (Fin k)),
    T ⊂ Finset.univ → T.card ≤ t → pir.queryViewDist i T = pir.queryViewDist i' T

/-- Lowering the collusion threshold preserves unconditional privacy. -/
theorem IsPrivate.mono {pir : PIRScheme F k n Q A Aux} {t t' : ℕ}
    (h : pir.IsPrivate t) (hle : t' ≤ t) : pir.IsPrivate t' :=
  fun i i' T hT hcard ↦ h i i' T hT (hcard.trans hle)

/-- Upload cost of a PIR scheme given query lengths `qSize i j` in field elements
(Definition 4, `def:comm`, `main.tex:414-422`). -/
def uploadCost (qSize : Fin n → Fin k → ℕ) : ℕ :=
  Finset.univ.sup fun i ↦ ∑ j : Fin k, qSize i j

/-- Download cost of a PIR scheme given answer lengths `aSize i j` in field elements
(Definition 4, `def:comm`, `main.tex:414-422`). -/
def downloadCost (aSize : Fin n → Fin k → ℕ) : ℕ :=
  Finset.univ.sup fun i ↦ ∑ j : Fin k, aSize i j

/-- Total communication cost ${\sf comm} = {\sf up} + {\sf down}$
(Definition 4, `def:comm`, `main.tex:414-422`). -/
def commCost (qSize aSize : Fin n → Fin k → ℕ) : ℕ :=
  uploadCost qSize + downloadCost aSize

/-- Download rate $\max_{i \in [n]} |x_i| / \sum_{j \in [k]} |a_j|$ for nonempty database
(`main.tex:432`). -/
def downloadRate [NeZero n] (itemSize : ℕ) (aSize : Fin n → Fin k → ℕ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (itemSize : ℚ) / (∑ j : Fin k, aSize i j : ℚ)

/-- Upload cost when every server query has constant size `c` field elements. -/
theorem uploadCost_const [NeZero n] (c : ℕ) :
    uploadCost (n := n) (k := k) (fun _ _ ↦ c) = k * c := by
  unfold uploadCost
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Finset.sup_const hne (k * c)

/-- Download cost when every server answer has constant size `c` field elements. -/
theorem downloadCost_const [NeZero n] (c : ℕ) :
    downloadCost (n := n) (k := k) (fun _ _ ↦ c) = k * c := by
  unfold downloadCost
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Finset.sup_const hne (k * c)

/-- Download rate when each item has size `itemSize` and each of the `k` servers returns `c`
field elements. -/
theorem downloadRate_const [NeZero n] (itemSize c : ℕ) :
    downloadRate (n := n) (k := k) itemSize (fun _ _ ↦ c) =
      (itemSize : ℚ) / ((k * c : ℕ) : ℚ) := by
  unfold downloadRate
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul]
  exact Finset.sup'_const hne ((itemSize : ℚ) / ((k * c : ℕ) : ℚ))

end PIRScheme

/-- A linear $k$-server $n$-dimensional PIR scheme over `F` (`main.tex:396`): each server answer
is a single linear combination `∑ r, coeffVec q r * x r` of the database vector `x`. -/
structure LinearPIRScheme (F : Type*) [Semiring F] (k n : ℕ) (Q Aux : Type*)
    extends PIRScheme F k n Q F Aux where
  /-- Linear combination coefficient vector induced by a server query. -/
  coeffVec : Q → (Fin n → F)
  /-- Each server answer equals the inner product of `coeffVec q` with the database `x`. -/
  answerGen_eq : ∀ (x : Fin n → F) (q : Q), answerGen x q = ∑ r : Fin n, coeffVec q r * x r

namespace LinearPIRScheme

variable {F : Type*} [Semiring F] {k n m : ℕ} {Q Aux : Type*}

/-- Apply a linear PIR server algorithm row-wise to an $m \times n$ database matrix
(`main.tex:630`). -/
@[expose] def answerGenMatrix (pir : LinearPIRScheme F k n Q Aux)
    (X : Matrix (Fin m) (Fin n) F) (q : Q) : Fin m → F :=
  fun row ↦ pir.answerGen (X row) q

/-- Row evaluation of `LinearPIRScheme.answerGenMatrix`. -/
theorem answerGenMatrix_apply (pir : LinearPIRScheme F k n Q Aux)
    (X : Matrix (Fin m) (Fin n) F) (q : Q) (row : Fin m) :
    pir.answerGenMatrix X q row = pir.answerGen (X row) q := rfl

/-- Apply a linear PIR client extraction algorithm row-wise to recover an $m$-element column
(`main.tex:630`). -/
@[expose] def extractMatrix (pir : LinearPIRScheme F k n Q Aux)
    (i : Fin n) (ans : Fin k → Fin m → F) (aux : Aux) : Fin m → F :=
  fun row ↦ pir.extract i (fun j ↦ ans j row) aux

/-- Row-wise correctness of a correct linear PIR scheme on an $m \times n$ matrix
(`main.tex:630`). -/
theorem extractMatrix_answerGenMatrix {pir : LinearPIRScheme F k n Q Aux}
    (hcorr : pir.IsCorrect) (i : Fin n) (X : Matrix (Fin m) (Fin n) F)
    (qa : (Fin k → Q) × Aux) (hqa : qa ∈ (pir.queriesGen i).support) :
    pir.extractMatrix i (fun j ↦ pir.answerGenMatrix X (qa.1 j)) qa.2 = fun row ↦ X row i := by
  funext row
  exact hcorr i (X row) qa hqa

end LinearPIRScheme

/-- A $k$-server block PIR scheme over `F` storing $n$ blocks of $b$ field elements each
(`main.tex:846-848`), used for the Bitar–El Rouayheb (BE) scheme. -/
structure BlockPIRScheme (F : Type*) (k n b : ℕ) (Q A Aux : Type*) where
  /-- Randomized client query generator taking block index `i : Fin n`. -/
  queriesGen : Fin n → PMF ((Fin k → Q) × Aux)
  /-- Deterministic server answer generator acting on the flattened $b n$-element database. -/
  answerGen : (Fin n × Fin b → F) → Q → A
  /-- Deterministic client extractor returning the $b$-element $i$-th block. -/
  extract : Fin n → (Fin k → A) → Aux → (Fin b → F)

namespace BlockPIRScheme

variable {F : Type*} {k n b : ℕ} {Q A Aux : Type*}

/-- Marginal distribution of the queries sent to a subset `T` of servers. -/
@[expose] noncomputable def queryViewDist (pir : BlockPIRScheme F k n b Q A Aux)
    (i : Fin n) (T : Finset (Fin k)) : PMF ((j : T) → Q) :=
  (pir.queriesGen i).map fun qa j ↦ qa.1 j.1

/-- Characterization of `BlockPIRScheme.queryViewDist` as a mapped query distribution. -/
theorem queryViewDist_eq_map (pir : BlockPIRScheme F k n b Q A Aux)
    (i : Fin n) (T : Finset (Fin k)) :
    pir.queryViewDist i T = (pir.queriesGen i).map fun qa j ↦ qa.1 j.1 := rfl

/-- Correctness of a block PIR scheme (`main.tex:846-848`). -/
@[expose] def IsCorrect (pir : BlockPIRScheme F k n b Q A Aux) : Prop :=
  ∀ (i : Fin n) (x : Fin n × Fin b → F) (qa : (Fin k → Q) × Aux),
    qa ∈ (pir.queriesGen i).support →
      pir.extract i (fun j ↦ pir.answerGen x (qa.1 j)) qa.2 = fun r ↦ x (i, r)

/-- Unconditional $t$-privacy of a block PIR scheme (`main.tex:846-848`, `main.tex:882`). -/
@[expose] def IsPrivate (pir : BlockPIRScheme F k n b Q A Aux) (t : ℕ) : Prop :=
  ∀ (i i' : Fin n) (T : Finset (Fin k)),
    T ⊂ Finset.univ → T.card ≤ t → pir.queryViewDist i T = pir.queryViewDist i' T

end BlockPIRScheme

/-! ### Committed Private Information Retrieval (Section 2.4) -/

/-- A $k$-server $m \times n$-dimensional Committed PIR (Com-PIR) scheme over a field `F`
(Definition 5, `def:cpir`, `main.tex:460-476`). -/
structure ComPIRScheme (F : Type*) (k m n : ℕ) (PP C Q A W Aux : Type*) where
  /-- Randomized trusted setup outputting public parameters `pp`. -/
  setup : PMF PP
  /-- Deterministic commitment generator taking `pp` and database `X : Matrix (Fin m) (Fin n) F`. -/
  commitmentGen : PP → Matrix (Fin m) (Fin n) F → C
  /-- Randomized client query generator taking `pp` and index `i : Fin n`. -/
  queriesGen : PP → Fin n → PMF ((Fin k → Q) × Aux)
  /-- Deterministic server answer generator. -/
  answerGen : PP → Matrix (Fin m) (Fin n) F → Q → A
  /-- Deterministic server witness generator. -/
  witnessGen : PP → Matrix (Fin m) (Fin n) F → Q → W
  /-- Deterministic client extraction and verification algorithm returning `some x_i` on
  acceptance or `none` ($\perp$) on rejection. -/
  extract : PP → C → Fin n → (Fin k → A × W) → Aux → Option (Fin m → F)

namespace ComPIRScheme

variable {F : Type*} {k m n : ℕ} {PP C Q A W Aux : Type*}

/-- Marginal distribution of queries sent to a subset `T` of servers under public parameters
`pp` (`main.tex:492-493`). -/
@[expose] noncomputable def queryViewDist (cpir : ComPIRScheme F k m n PP C Q A W Aux)
    (pp : PP) (i : Fin n) (T : Finset (Fin k)) : PMF ((j : T) → Q) :=
  (cpir.queriesGen pp i).map fun qa j ↦ qa.1 j.1

/-- Correctness of a Com-PIR scheme (Definition 6, `def:correctness2`, `main.tex:483-490`):
when all servers are honest, the client accepts and recovers the $i$-th column of `X`. -/
@[expose] def IsCorrect (cpir : ComPIRScheme F k m n PP C Q A W Aux) : Prop :=
  ∀ (i : Fin n) (X : Matrix (Fin m) (Fin n) F) (pp : PP),
    pp ∈ cpir.setup.support →
      ∀ (qa : (Fin k → Q) × Aux), qa ∈ (cpir.queriesGen pp i).support →
        cpir.extract pp (cpir.commitmentGen pp X) i
          (fun j ↦ (cpir.answerGen pp X (qa.1 j), cpir.witnessGen pp X (qa.1 j))) qa.2 =
          some (fun row ↦ X row i)

/-- Unconditional $t$-privacy of a Com-PIR scheme (Definition 7, `main.tex:492-493`). -/
@[expose] def IsPrivate (cpir : ComPIRScheme F k m n PP C Q A W Aux) (t : ℕ) : Prop :=
  ∀ (pp : PP), pp ∈ cpir.setup.support →
    ∀ (i i' : Fin n) (T : Finset (Fin k)),
      T ⊂ Finset.univ → T.card ≤ t → cpir.queryViewDist pp i T = cpir.queryViewDist pp i' T

/-- Merge adversarial answers and witnesses from servers in `B` with honest server responses
from `[k] \ B` (`main.tex:509-513`). -/
@[expose] def mergeResponses [DecidableEq (Fin k)]
    (cpir : ComPIRScheme F k m n PP C Q A W Aux)
    (pp : PP) (X : Matrix (Fin m) (Fin n) F) (qs : Fin k → Q)
    (B : Finset (Fin k)) (advResp : (j : B) → A × W) : Fin k → A × W :=
  fun j ↦
    if hj : j ∈ B then
      advResp ⟨j, hj⟩
    else
      (cpir.answerGen pp X (qs j), cpir.witnessGen pp X (qs j))

/-- Value of `mergeResponses` on a corrupted server `j ∈ B`. -/
theorem mergeResponses_of_mem [DecidableEq (Fin k)]
    (cpir : ComPIRScheme F k m n PP C Q A W Aux)
    (pp : PP) (X : Matrix (Fin m) (Fin n) F) (qs : Fin k → Q)
    (B : Finset (Fin k)) (advResp : (j : B) → A × W) {j : Fin k} (hj : j ∈ B) :
    cpir.mergeResponses pp X qs B advResp j = advResp ⟨j, hj⟩ := by
  simp [mergeResponses, hj]

/-- Value of `mergeResponses` on an honest server `j ∉ B`. -/
theorem mergeResponses_of_notMem [DecidableEq (Fin k)]
    (cpir : ComPIRScheme F k m n PP C Q A W Aux)
    (pp : PP) (X : Matrix (Fin m) (Fin n) F) (qs : Fin k → Q)
    (B : Finset (Fin k)) (advResp : (j : B) → A × W) {j : Fin k} (hj : j ∉ B) :
    cpir.mergeResponses pp X qs B advResp j =
      (cpir.answerGen pp X (qs j), cpir.witnessGen pp X (qs j)) := by
  simp [mergeResponses, hj]

/-- Winning condition of the Com-PIR verifiability experiment (Definition 8, `main.tex:514`):
the extracted output $\hat{x}_i$ is accepted (`some y`) and differs from the true column $x_i$. -/
@[expose] def verifWin [DecidableEq F] (X : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (out : Option (Fin m → F)) : Bool :=
  match out with
  | none => false
  | some y => decide (y ≠ fun row ↦ X row i)

/-- The winning predicate holds if and only if extraction returned `some y` with `y ≠ x_i`. -/
theorem verifWin_eq_true_iff [DecidableEq F] (X : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (out : Option (Fin m → F)) :
    verifWin X i out = true ↔ ∃ y, out = some y ∧ y ≠ fun row ↦ X row i := by
  cases out with
  | none => simp [verifWin]
  | some y => simp [verifWin]

/-- Security experiment ${\sf EXP}_{\mathcal{A},\Pi}(k, m, n, \mathbf{x}, i, B)$ for
verifiability of a Com-PIR scheme (Definition 8, `main.tex:497-516`). -/
noncomputable def verifiabilityExp [DecidableEq F]
    (cpir : ComPIRScheme F k m n PP C Q A W Aux)
    (X : Matrix (Fin m) (Fin n) F) (i : Fin n) (B : Finset (Fin k))
    (adv : PP → ((j : B) → Q) → PMF ((j : B) → A × W)) : Game :=
  cpir.setup.bind fun pp ↦
    (cpir.queriesGen pp i).bind fun qa ↦
      (adv pp fun j ↦ qa.1 j.1).map fun advResp ↦
        verifWin X i (cpir.extract pp (cpir.commitmentGen pp X) i
          (cpir.mergeResponses pp X qa.1 B advResp) qa.2)

end ComPIRScheme

/-! ### Linear Map Commitments (Section 3.1 & Appendix A) -/

/-- An $n$-dimensional Linear Map Commitment (LMC) scheme over a field `F`
(Definition 9, `def:LMC`, `main.tex:534-544`). -/
structure LMCScheme (F : Type*) (n : ℕ) (PP C W : Type*) where
  /-- Randomized setup outputting public parameters `pp`. -/
  setup : PMF PP
  /-- Deterministic commitment algorithm mapping `x : Fin n → F` to a commitment `C`. -/
  commitmentGen : PP → (Fin n → F) → C
  /-- Deterministic witness generator proving `y = c · x`. -/
  witnessGen : PP → (Fin n → F) → (Fin n → F) → F → W
  /-- Deterministic verification algorithm accepting (`true`) or rejecting (`false`) `y = c · x`. -/
  verify : PP → C → (Fin n → F) → F → W → Bool

namespace LMCScheme

variable {F : Type*} {n : ℕ} {PP C W : Type*}

/-- Correctness of an LMC scheme (referenced in Lemma 1, `main.tex:635`): honest commitments
and witnesses for `y = ∑ r, c r * x r` always verify. -/
@[expose] def IsCorrect [Semiring F] (lmc : LMCScheme F n PP C W) : Prop :=
  ∀ (pp : PP), pp ∈ lmc.setup.support →
    ∀ (x c : Fin n → F),
      let y := ∑ r : Fin n, c r * x r
      lmc.verify pp (lmc.commitmentGen pp x) c y (lmc.witnessGen pp x c y) = true

/-- Winning event of the single-combination Function Binding experiment for LMC
(Definition 10, `def:binding`, `main.tex:789-803`): verification accepts `(C, c, y, w)` while
no vector `x : Fin n → F` satisfies `∑ j, c j * x j = y`. -/
@[expose] def FunctionBindingWin [Semiring F] (lmc : LMCScheme F n PP C W)
    (pp : PP) (com : C) (c : Fin n → F) (y : F) (w : W) : Prop :=
  lmc.verify pp com c y w = true ∧ ¬ ∃ x : Fin n → F, ∑ j : Fin n, c j * x j = y

/-- Function-binding security game for an LMC scheme
(Definition 10, `def:binding`, `main.tex:789-803`). -/
noncomputable def functionBindingExp [Semiring F] (lmc : LMCScheme F n PP C W)
    (adv : PP → PMF (C × (Fin n → F) × F × W)) : Game :=
  let _ := Classical.propDecidable
  lmc.setup.bind fun pp ↦
    (adv pp).map fun out ↦
      decide (lmc.FunctionBindingWin pp out.1 out.2.1 out.2.2.1 out.2.2.2)

end LMCScheme

/-- Over a field `F`, there is no vector `x` with `∑ j, c j * x j = y` if and only if
`c = 0` and `y ≠ 0`. -/
theorem not_exists_dotProduct_eq_iff {F : Type*} [Field F] {n : ℕ}
    (c : Fin n → F) (y : F) :
    (¬ ∃ x : Fin n → F, ∑ j : Fin n, c j * x j = y) ↔ c = 0 ∧ y ≠ 0 := by
  classical
  constructor
  · intro h
    have hc : c = 0 := by
      by_contra hne
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
      refine h ⟨Pi.single j₀ (y * (c j₀)⁻¹), ?_⟩
      rw [Finset.sum_eq_single j₀]
      · simp [Pi.single_eq_same, mul_comm (c j₀), mul_assoc, inv_mul_cancel₀ hj₀]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    subst hc
    refine ⟨rfl, fun hy ↦ h ⟨0, by simp [hy]⟩⟩
  · rintro ⟨rfl, hy⟩ ⟨x, hx⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hx
    exact hy hx.symm

/-! ### Generic Construction of Committed PIR (Section 3.2) -/

/-- Hash each column of an $m \times n$ database matrix `X` using `h` (`main.tex:608`, `621`). -/
@[expose] def colHashes {F : Type*} {m n : ℕ} (h : (Fin m → F) → F)
    (X : Matrix (Fin m) (Fin n) F) : Fin n → F :=
  fun j ↦ h (fun row ↦ X row j)

/-- Entry evaluation of `colHashes`. -/
theorem colHashes_apply {F : Type*} {m n : ℕ} (h : (Fin m → F) → F)
    (X : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    colHashes h X j = h (fun row ↦ X row j) := rfl

/-- Generic construction of a $k$-server $m \times n$-dimensional Com-PIR scheme combining
an $n$-dimensional LMC `lmc`, a linear PIR scheme `pir₀`, and a hash function `h`
(`subsec:generic`, `main.tex:618-633`).

The client stores its own queries `(qs, pirAux)` inside `Aux` so that `extract` can compute
the linear combination vectors `pir₀.coeffVec (qs j)` without altering the server-visible
queries (`main.tex:625`). -/
@[expose] noncomputable def genericComPIR {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    (lmc : LMCScheme F n PP C W)
    (pir₀ : LinearPIRScheme F k n Q Aux)
    (h : (Fin m → F) → F) :
    ComPIRScheme F k m n PP C Q ((Fin m → F) × F) W ((Fin k → Q) × Aux) where
  setup := lmc.setup
  commitmentGen pp X := lmc.commitmentGen pp (colHashes h X)
  queriesGen _ i := (pir₀.queriesGen i).map fun qa ↦ (qa.1, (qa.1, qa.2))
  answerGen _ X q := (pir₀.answerGenMatrix X q, pir₀.answerGen (colHashes h X) q)
  witnessGen pp X q :=
    lmc.witnessGen pp (colHashes h X) (pir₀.coeffVec q) (pir₀.answerGen (colHashes h X) q)
  extract pp com i aw aux :=
    let qs := aux.1
    let pirAux := aux.2
    if ∀ j : Fin k, lmc.verify pp com (pir₀.coeffVec (qs j)) (aw j).1.2 (aw j).2 = true then
      let hHat := pir₀.extract i (fun j ↦ (aw j).1.2) pirAux
      let xHat := pir₀.extractMatrix i (fun j ↦ (aw j).1.1) pirAux
      if h xHat = hHat then some xHat else none
    else
      none

/-- Query generation in `genericComPIR`. -/
theorem genericComPIR_queriesGen {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    (lmc : LMCScheme F n PP C W) (pir₀ : LinearPIRScheme F k n Q Aux)
    (h : (Fin m → F) → F) (pp : PP) (i : Fin n) :
    (genericComPIR lmc pir₀ h).queriesGen pp i =
      (pir₀.queriesGen i).map fun qa ↦ (qa.1, (qa.1, qa.2)) := rfl

/-- Answer generation in `genericComPIR`. -/
theorem genericComPIR_answerGen {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    (lmc : LMCScheme F n PP C W) (pir₀ : LinearPIRScheme F k n Q Aux)
    (h : (Fin m → F) → F) (pp : PP) (X : Matrix (Fin m) (Fin n) F) (q : Q) :
    (genericComPIR lmc pir₀ h).answerGen pp X q =
      (pir₀.answerGenMatrix X q, pir₀.answerGen (colHashes h X) q) := rfl

/-- Witness generation in `genericComPIR`. -/
theorem genericComPIR_witnessGen {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    (lmc : LMCScheme F n PP C W) (pir₀ : LinearPIRScheme F k n Q Aux)
    (h : (Fin m → F) → F) (pp : PP) (X : Matrix (Fin m) (Fin n) F) (q : Q) :
    (genericComPIR lmc pir₀ h).witnessGen pp X q =
      lmc.witnessGen pp (colHashes h X) (pir₀.coeffVec q)
        (pir₀.answerGen (colHashes h X) q) := rfl

/-- **Lemma 1 (Correctness)** (`main.tex:634-640`): the Com-PIR scheme produced by the generic
construction is correct whenever the underlying LMC and linear PIR schemes are correct. -/
theorem genericComPIR_isCorrect {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    {lmc : LMCScheme F n PP C W} {pir₀ : LinearPIRScheme F k n Q Aux}
    (hLMC : lmc.IsCorrect) (hPIR : pir₀.IsCorrect) (h : (Fin m → F) → F) :
    (genericComPIR lmc pir₀ h).IsCorrect := by
  intro i X pp hpp qa hqa
  simp only [genericComPIR, PMF.mem_support_map_iff] at hqa
  obtain ⟨qa₀, hqa₀, rfl⟩ := hqa
  dsimp only [genericComPIR]
  have hver : ∀ j : Fin k,
      lmc.verify pp (lmc.commitmentGen pp (colHashes h X)) (pir₀.coeffVec (qa₀.1 j))
        (pir₀.answerGen (colHashes h X) (qa₀.1 j))
        (lmc.witnessGen pp (colHashes h X) (pir₀.coeffVec (qa₀.1 j))
          (pir₀.answerGen (colHashes h X) (qa₀.1 j))) = true := by
    intro j
    rw [pir₀.answerGen_eq (colHashes h X) (qa₀.1 j)]
    exact hLMC pp hpp (colHashes h X) (pir₀.coeffVec (qa₀.1 j))
  rw [ite_eq_left hver]
  have hx : pir₀.extractMatrix i (fun j ↦ pir₀.answerGenMatrix X (qa₀.1 j)) qa₀.2 =
      fun row ↦ X row i :=
    pir₀.extractMatrix_answerGenMatrix hPIR i X qa₀ hqa₀
  have hh : pir₀.extract i (fun j ↦ pir₀.answerGen (colHashes h X) (qa₀.1 j)) qa₀.2 =
      colHashes h X i :=
    hPIR i (colHashes h X) qa₀ hqa₀
  rw [hx, hh]
  simp only [colHashes, ↓reduceIte]

/-- **Lemma 1 (Privacy)** (`main.tex:634-640`): the Com-PIR scheme produced by the generic
construction is unconditionally $t$-private whenever the underlying linear PIR scheme is
$t$-private, since server-visible queries are identical. -/
theorem genericComPIR_isPrivate {F : Type*} [Semiring F] [DecidableEq F]
    {k m n t : ℕ} {PP C Q W Aux : Type*}
    (lmc : LMCScheme F n PP C W) {pir₀ : LinearPIRScheme F k n Q Aux}
    (hpriv : pir₀.IsPrivate t) (h : (Fin m → F) → F) :
    (genericComPIR lmc pir₀ h).IsPrivate t := by
  intro pp _ i i' T hT hcard
  have hview (idx : Fin n) :
      (genericComPIR lmc pir₀ h).queryViewDist pp idx T = pir₀.queryViewDist idx T := by
    simp only [ComPIRScheme.queryViewDist, PIRScheme.queryViewDist, genericComPIR, PMF.map_comp]
    rfl
  rw [hview i, hview i']
  exact hpriv i i' T hT hcard

/-- **Appendix A event decomposition** (`main.tex:811-814`): when the underlying linear PIR
scheme is correct, if the generic Com-PIR extractor accepts an incorrect column `xHat ≠ x_i`
against a coalition `B ⊆ [k]` of malicious servers, then either `xHat` collides with `x_i`
under `h` or some server `j ∈ B` produced an incorrect hash answer that nonetheless passed
`lmc.verify`. -/
theorem genericComPIR_extract_some_ne_dichotomy {F : Type*} [Semiring F] [DecidableEq F]
    {k m n : ℕ} {PP C Q W Aux : Type*}
    {lmc : LMCScheme F n PP C W} {pir₀ : LinearPIRScheme F k n Q Aux}
    (hPIR : pir₀.IsCorrect) (h : (Fin m → F) → F)
    (pp : PP) (X : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (hqa₀ : qa₀ ∈ (pir₀.queriesGen i).support)
    (B : Finset (Fin k)) (advResp : (j : B) → ((Fin m → F) × F) × W)
    {xHat : Fin m → F}
    (hext : (genericComPIR lmc pir₀ h).extract pp ((genericComPIR lmc pir₀ h).commitmentGen pp X) i
      ((genericComPIR lmc pir₀ h).mergeResponses pp X qa₀.1 B advResp) (qa₀.1, qa₀.2) = some xHat)
    (hne : xHat ≠ fun row ↦ X row i) :
    (xHat ≠ (fun row ↦ X row i) ∧ h xHat = h (fun row ↦ X row i)) ∨
      ∃ j : B,
        lmc.verify pp (lmc.commitmentGen pp (colHashes h X)) (pir₀.coeffVec (qa₀.1 j.1))
          (advResp j).1.2 (advResp j).2 = true ∧
        (advResp j).1.2 ≠ ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes h X r := by
  let cpir := genericComPIR lmc pir₀ h
  let aw := cpir.mergeResponses pp X qa₀.1 B advResp
  change (if ∀ j : Fin k, lmc.verify pp (lmc.commitmentGen pp (colHashes h X))
      (pir₀.coeffVec (qa₀.1 j)) (aw j).1.2 (aw j).2 = true then
      if h (pir₀.extractMatrix i (fun j ↦ (aw j).1.1) qa₀.2) =
          pir₀.extract i (fun j ↦ (aw j).1.2) qa₀.2 then
        some (pir₀.extractMatrix i (fun j ↦ (aw j).1.1) qa₀.2)
      else none
    else none) = some xHat at hext
  split_ifs at hext with hver hhash
  · injection hext with hxEq
    subst hxEq
    by_cases hheq : pir₀.extract i (fun j ↦ (aw j).1.2) qa₀.2 = colHashes h X i
    · left
      exact ⟨hne, hhash.trans hheq⟩
    · right
      have hbad : ∃ j : Fin k, (aw j).1.2 ≠ pir₀.answerGen (colHashes h X) (qa₀.1 j) := by
        by_contra hall
        push Not at hall
        have heq_fun : (fun j ↦ (aw j).1.2) = fun j ↦ pir₀.answerGen (colHashes h X) (qa₀.1 j) :=
          funext hall
        rw [heq_fun] at hheq
        exact hheq (hPIR i (colHashes h X) qa₀ hqa₀)
      obtain ⟨j, hj⟩ := hbad
      have hjB : j ∈ B := by
        by_contra hjNotB
        apply hj
        simp [aw, cpir, ComPIRScheme.mergeResponses, hjNotB, genericComPIR]
      refine ⟨⟨j, hjB⟩, ?_, ?_⟩
      · have hvj := hver j
        simpa [aw, cpir, ComPIRScheme.mergeResponses, hjB] using hvj
      · rw [← pir₀.answerGen_eq (colHashes h X) (qa₀.1 j)]
        simpa [aw, cpir, ComPIRScheme.mergeResponses, hjB] using hj

end Papers.arxiv_2302_01733
