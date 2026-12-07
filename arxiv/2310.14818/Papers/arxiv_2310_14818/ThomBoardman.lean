module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v2, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14818.Definitions
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Nat.Choose.Basic

/-!
# Thom-Boardman Minor Systems, Row Replacement, and Adjugate Derivations

Formalization of Sections `\label{sec:B}`, the $\mathcal{B}$-vanishing part of
`\label{sec:morin}`, and `\label{sec:count}` of Mike R. Jeffrey,
*Elementary catastrophes underlying bifurcations of vector fields and PDEs* (`arXiv:2310.14818v2`),
developing the iterated Thom-Boardman minor systems, hyperplane row-replacement invariance, and the
adjugate directional derivation filtration on $\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

* `matCorank`, `tbStepCount`, `tbHeight`, `minorPairEquiv`, `tbSystem`, `contDiffAt_tbSystem`,
  `orderEmb_fin_eq_finCongr`, `tbSystem_replicate_zero`, `tbHeight_replicate_one`,
  `tbSystem_replicate_one_inr`, `IsBoardmanPrefixAt`, `HasBoardmanSymbolAt`,
  `boardmanPrefix_antitone`: matrix column corank, iterated minor systems
  $\Delta^{i_j}\cdots\Delta^{i_1}\mathbf{F}$, Boardman symbols, and prefix monotonicity.
* `minRowRank_of_full`, `corank_one_of_bDet_one_eq_zero_of_hasFullSubrankAt`,
  `span_row_jacobianMap_updateRow_eq`, `bDetSeq_one_eq_zero_forall_of_exists`: hyperplane
  invariance under full subrank and order-2 permutation vanishing (`\label{thm:sing}`, repaired
  `\label{thm:Br}`).
* `adjugateCol`, `vecDerivOp`, `dirDeriv`, `dirDerivZero`, `VanishesOrder`,
  `contDiffAt_adjugateCol`, `vecDerivOp_eq_fderiv`, `dirDerivZero_eq_vecDerivOp`,
  `contDiffAt_vecDerivOp`, `iterate_vecDerivOp_congr`, `contDiffAt_eventually_differentiableAt`,
  `iterate_vecDerivOp_zero`, `iterate_vecDerivOp_sub`, `iterate_vecDerivOp_finset_sum`,
  `iterate_vecDerivOp_mul_eq_zero_of_vanishes`, `bDet_succ_eq_dirDerivZero`,
  `bDet_succ_eq_iterate_dirDerivZero`, `bDet_eq_zero_iff_vanishesOrder`,
  `bDetSeq_eq_zero_of_forall_bDet_eq_zero`, `bDetSeq_eq_zero_iff_bDet_succ_eq_zero`: adjugate
  directional derivations, vanishing-order filtration, and permutation-invariance of
  $\mathcal{B}_{m+1, K}$.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v2`):
  - Sections `\label{sec:B}`, and `\label{sec:count}`.
  - Sections `\label{sec:morin}` and `\label{sec:proofs}`.

## Formalization Notes (`BG-TB-unifiedR.tex`, `arXiv:2310.14818v2`)

* `\label{thm:Br}` (L662-664, L723): writes $\nabla\mathcal{B}_{2,k}(0;0)=0$ where scalar
  vanishing $\mathcal{B}_{2,k}(0;0)=0$ is intended and used in `\label{thm:Brall}` (L729); for a
  planar cusp, $\nabla\mathcal{B}_{2,1}(0;0)\neq 0$ (see `exists_cusp_fderiv_bDetSeq_ne_zero` in
  `Papers.arxiv_2310_14818.MorinEquivalence`).
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Matrix corank and the Thom-Boardman minor systems -/

section ThomBoardmanSystem

/-- The column corank `n - M.rank` of a `P × n` real matrix `M`. -/
noncomputable def matCorank {P n : ℕ} (M : Matrix (Fin P) (Fin n) ℝ) : ℕ := n - M.rank

/-- Definitional equation for `Papers.arxiv_2310_14818.matCorank`. -/
theorem matCorank_def {P n : ℕ} (M : Matrix (Fin P) (Fin n) ℝ) :
    matCorank M = n - M.rank := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.matCorank`. -/
@[simp, grind =] theorem matCorank_apply {P n : ℕ} (M : Matrix (Fin P) (Fin n) ℝ) :
    matCorank M = n - M.rank := by rfl

/-- For `i ≤ n`, `M : Matrix (Fin P) (Fin n) ℝ` has corank at least `i` if and only if every
`(n + 1 - i) × (n + 1 - i)` minor of `M` vanishes. -/
theorem matCorank_ge_iff_forall_det_submatrix_eq_zero {P n i : ℕ}
    (hin : i ≤ n) (M : Matrix (Fin P) (Fin n) ℝ) :
    i ≤ matCorank M ↔
      ∀ (r : Fin (n + 1 - i) ↪ Fin P) (c : Fin (n + 1 - i) ↪ Fin n),
        (M.submatrix r c).det = 0 := by
  have hrank_le : M.rank ≤ n := by simpa using M.rank_le_card_width
  rw [show i ≤ matCorank M ↔ M.rank ≤ n - i from by rw [matCorank_apply]; omega,
    Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  let e : Fin (n - i + 1) ≃ Fin (n + 1 - i) := finCongr (by omega)
  exact ⟨fun h r c ↦ (Matrix.det_submatrix_equiv_self e (M.submatrix r c)).symm.trans
      (h (e.toEmbedding.trans r) (e.toEmbedding.trans c)),
    fun h r c ↦ (Matrix.det_submatrix_equiv_self e.symm (M.submatrix r c)).symm.trans
      (h (e.symm.toEmbedding.trans r) (e.symm.toEmbedding.trans c))⟩

/-- `M : Matrix (Fin P) (Fin n) ℝ` has corank `0` iff some `n × n` minor `(M.submatrix r id).det`
is nonzero. -/
theorem matCorank_eq_zero_iff_exists_det_submatrix_ne_zero {P n : ℕ}
    (M : Matrix (Fin P) (Fin n) ℝ) :
    matCorank M = 0 ↔ ∃ r : Fin n ↪ Fin P, (M.submatrix r id).det ≠ 0 := by
  have hrank_le : M.rank ≤ n := by simpa using M.rank_le_card_width
  rw [show matCorank M = 0 ↔ n ≤ M.rank from by rw [matCorank_apply]; omega,
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, hrc⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r, Function.Embedding.refl (Fin n), hr⟩⟩
  let σ := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
  exact ⟨r, (mul_ne_zero_iff.mp (Matrix.det_permute' σ (M.submatrix r id) ▸ hrc)).2⟩

/-- Number of `(n + 1 - i) × (n + 1 - i)` minors appended at a Thom-Boardman step with symbol `i`
on an `H × n` Jacobian matrix (`0` outside `1 ≤ i ≤ n`). -/
@[expose] def tbStepCount (n H i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ n then Nat.choose n (n + 1 - i) * Nat.choose H (n + 1 - i) else 0

/-- Definitional equation for `Papers.arxiv_2310_14818.tbStepCount`. -/
theorem tbStepCount_def (n H i : ℕ) : tbStepCount n H i =
    if 1 ≤ i ∧ i ≤ n then Nat.choose n (n + 1 - i) * Nat.choose H (n + 1 - i) else 0 := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.tbStepCount`. -/
@[simp, grind =] theorem tbStepCount_apply (n H i : ℕ) : tbStepCount n H i =
    if 1 ≤ i ∧ i ≤ n then Nat.choose n (n + 1 - i) * Nat.choose H (n + 1 - i) else 0 := by rfl

/-- Total component count `∑_{k=0}^j N_k` of the iterated Thom-Boardman system
`Δ^{i_j} ⋯ Δ^{i_1} F`, starting at `N_0 = n` and adding `tbStepCount n H i` at each step. -/
@[expose] def tbHeight (n : ℕ) : ∀ {j : ℕ}, (Fin j → ℕ) → ℕ
  | 0, _ => n
  | j + 1, I => let H := tbHeight n (Fin.init I); H + tbStepCount n H (I (Fin.last j))

/-- Definitional equation for `Papers.arxiv_2310_14818.tbHeight`. -/
theorem tbHeight_def (n : ℕ) : ∀ {j : ℕ} (I : Fin j → ℕ), tbHeight n I = match j, I with
    | 0, _ => n
    | j' + 1, I' =>
        let H := tbHeight n (Fin.init I'); H + tbStepCount n H (I' (Fin.last j')) := by
  intro j _; cases j <;> rfl

/-- Base case `j = 0` for `Papers.arxiv_2310_14818.tbHeight`. -/
@[simp, grind =] theorem tbHeight_zero (n : ℕ) (I : Fin 0 → ℕ) : tbHeight n I = n := by rfl

/-- Inductive step for `Papers.arxiv_2310_14818.tbHeight`. -/
@[simp, grind =] theorem tbHeight_succ (n j : ℕ) (I : Fin (j + 1) → ℕ) : tbHeight n I =
    tbHeight n (Fin.init I) + tbStepCount n (tbHeight n (Fin.init I)) (I (Fin.last j)) := by rfl

/-- Height monotonicity across Thom-Boardman iterations: `n ≤ tbHeight n I`. -/
theorem le_tbHeight (n : ℕ) : ∀ {j : ℕ} (I : Fin j → ℕ), n ≤ tbHeight n I
  | 0, _ => le_rfl
  | _ + 1, I => le_trans (le_tbHeight n (Fin.init I)) (Nat.le_add_right _ _)

/-- Canonical enumeration of ordered `k × k` minor index pairs on an `H × n` matrix. -/
noncomputable def minorPairEquiv (n H k : ℕ) :
    ↥(((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ
      ((Finset.univ : Finset (Fin H)).powersetCard k)) ≃
      Fin (Nat.choose n k * Nat.choose H k) :=
  Fintype.equivFinOfCardEq
    (by simp only [Fintype.card_coe, Finset.card_product, Finset.card_powersetCard,
      Finset.card_fin])

/-- Definitional equation for `Papers.arxiv_2310_14818.minorPairEquiv`. -/
theorem minorPairEquiv_def (n H k : ℕ) : minorPairEquiv n H k =
    Fintype.equivFinOfCardEq
      (by simp only [Fintype.card_coe, Finset.card_product, Finset.card_powersetCard,
        Finset.card_fin]) := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.minorPairEquiv`. -/
@[simp, grind =] theorem minorPairEquiv_apply (n H k : ℕ)
    (q : ↥(((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ
      ((Finset.univ : Finset (Fin H)).powersetCard k))) :
    minorPairEquiv n H k q =
      Fintype.equivFinOfCardEq
        (by simp only [Fintype.card_coe, Finset.card_product, Finset.card_powersetCard,
          Finset.card_fin]) q := by rfl

/-- Iterated Thom-Boardman system `Δ^{i_j} ⋯ Δ^{i_1} F : (Fin n → ℝ) → (Fin (tbHeight n I) → ℝ)`,
stacking `tbSystem F (Fin.init I)` above all `(n + 1 - i) × (n + 1 - i)` ordered minors of
`jacobianMap (tbSystem F (Fin.init I))`. -/
noncomputable def tbSystem {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ {j : ℕ} (I : Fin j → ℕ), (Fin n → ℝ) → (Fin (tbHeight n I) → ℝ)
  | 0, _, y => F y
  | j + 1, I, y => fun p ↦
      match finSumFinEquiv.symm (Fin.cast (tbHeight_succ n j I) p) with
      | Sum.inl a => tbSystem F (Fin.init I) y a
      | Sum.inr b =>
          if hi : 1 ≤ I (Fin.last j) ∧ I (Fin.last j) ≤ n then
            let q := (minorPairEquiv n (tbHeight n (Fin.init I)) (n + 1 - I (Fin.last j))).symm
              (Fin.cast (by simp [tbStepCount_apply, hi]) b)
            ((jacobianMap (tbSystem F (Fin.init I)) y).submatrix
              (q.1.2.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).2).2)
              (q.1.1.orderEmbOfFin
                (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).1).2)).det
          else Fin.elim0 (Fin.cast (by simp [tbStepCount_apply, hi]) b)

/-- Definitional equation for `Papers.arxiv_2310_14818.tbSystem`. -/
theorem tbSystem_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ {j : ℕ} (I : Fin j → ℕ), tbSystem F I = match j, I with
      | 0, _ => F
      | j' + 1, I' => fun y p ↦
          match finSumFinEquiv.symm (Fin.cast (tbHeight_succ n j' I') p) with
          | Sum.inl a => tbSystem F (Fin.init I') y a
          | Sum.inr b =>
              if hi : 1 ≤ I' (Fin.last j') ∧ I' (Fin.last j') ≤ n then
                let q := (minorPairEquiv n (tbHeight n (Fin.init I'))
                    (n + 1 - I' (Fin.last j'))).symm
                  (Fin.cast (by simp [tbStepCount_apply, hi]) b)
                ((jacobianMap (tbSystem F (Fin.init I')) y).submatrix
                  (q.1.2.orderEmbOfFin
                    (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).2).2)
                  (q.1.1.orderEmbOfFin
                    (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).1).2)).det
              else Fin.elim0 (Fin.cast (by simp [tbStepCount_apply, hi]) b) := by
  intro j _; cases j <;> rfl

/-- Base case `j = 0` for `Papers.arxiv_2310_14818.tbSystem`. -/
@[simp, grind =] theorem tbSystem_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (I : Fin 0 → ℕ) :
    tbSystem F I = F := by rfl

/-- Preserved upper-block components of `Papers.arxiv_2310_14818.tbSystem` at step `j + 1`. -/
theorem tbSystem_apply_inl {n j : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (I : Fin (j + 1) → ℕ)
    (y : Fin n → ℝ) (a : Fin (tbHeight n (Fin.init I))) :
    tbSystem F I y (Fin.cast (tbHeight_succ n j I).symm (finSumFinEquiv (Sum.inl a))) =
      tbSystem F (Fin.init I) y a := by
  dsimp only [tbSystem]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]

/-- Every `(n + 1 - i) × (n + 1 - i)` ordered minor of `jacobianMap (tbSystem F (Fin.init I))`
appears as a lower-block component of `tbSystem F I` when `1 ≤ i ≤ n`. -/
theorem exists_tbSystem_apply_inr_eq_minor {n j : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (I : Fin (j + 1) → ℕ) (hi : 1 ≤ I (Fin.last j) ∧ I (Fin.last j) ≤ n)
    (s : Finset (Fin (tbHeight n (Fin.init I)))) (hs : s.card = n + 1 - I (Fin.last j))
    (t : Finset (Fin n)) (ht : t.card = n + 1 - I (Fin.last j)) :
    ∃ b : Fin (tbStepCount n (tbHeight n (Fin.init I)) (I (Fin.last j))),
      ∀ y : Fin n → ℝ,
        tbSystem F I y (Fin.cast (tbHeight_succ n j I).symm (finSumFinEquiv (Sum.inr b))) =
          ((jacobianMap (tbSystem F (Fin.init I)) y).submatrix
            (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det := by
  let q : ↥(((Finset.univ : Finset (Fin n)).powersetCard (n + 1 - I (Fin.last j))) ×ˢ
      ((Finset.univ : Finset (Fin (tbHeight n (Fin.init I)))).powersetCard
        (n + 1 - I (Fin.last j)))) :=
    ⟨(t, s), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩⟩
  let b : Fin (tbStepCount n (tbHeight n (Fin.init I)) (I (Fin.last j))) :=
    Fin.cast (by simp [tbStepCount_apply, hi]) (minorPairEquiv _ _ _ q)
  refine ⟨b, fun y ↦ ?_⟩
  dsimp only [tbSystem]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  dsimp only; split_ifs
  have hq : ∀ {p}, (minorPairEquiv n (tbHeight n (Fin.init I)) (n + 1 - I (Fin.last j))).symm
      (Fin.cast p b) = q := fun {p} ↦ by
    dsimp only [b]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  simp only [hq]; dsimp only [q]

/-- Every lower-block component of `tbSystem F I` (when `1 ≤ I (Fin.last j) ≤ n`) is an
ordered `(n + 1 - i) × (n + 1 - i)` minor of `jacobianMap (tbSystem F (Fin.init I))`. -/
theorem tbSystem_apply_inr_eq_minor {n j : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (I : Fin (j + 1) → ℕ) (hi : 1 ≤ I (Fin.last j) ∧ I (Fin.last j) ≤ n)
    (b : Fin (tbStepCount n (tbHeight n (Fin.init I)) (I (Fin.last j)))) :
    ∃ (s : Finset (Fin (tbHeight n (Fin.init I)))) (hs : s.card = n + 1 - I (Fin.last j))
      (t : Finset (Fin n)) (ht : t.card = n + 1 - I (Fin.last j)),
      ∀ y : Fin n → ℝ,
        tbSystem F I y (Fin.cast (tbHeight_succ n j I).symm (finSumFinEquiv (Sum.inr b))) =
          ((jacobianMap (tbSystem F (Fin.init I)) y).submatrix
            (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det := by
  let q := (minorPairEquiv n (tbHeight n (Fin.init I)) (n + 1 - I (Fin.last j))).symm
    (Fin.cast (by simp [tbStepCount_apply, hi]) b)
  refine ⟨q.1.2, (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).2).2,
    q.1.1, (Finset.mem_powersetCard.mp (Finset.mem_product.mp q.2).1).2, fun y ↦ ?_⟩
  dsimp only [tbSystem]; rw [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  dsimp only; split_ifs; rfl

/-- `C^k` regularity propagation for `Papers.arxiv_2310_14818.tbSystem`. -/
theorem contDiffAt_tbSystem {n : ℕ} :
    ∀ {j : ℕ} (I : Fin j → ℕ) {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
      {k : WithTop ℕ∞}, ContDiffAt ℝ ((j : WithTop ℕ∞) + k) F x₀ →
      ContDiffAt ℝ k (tbSystem F I) x₀
  | 0, _, _, _, _, hF => by rw [tbSystem_zero]; exact hF.of_le (by simp)
  | j + 1, I, F, x₀, k, hF => by
    have hG := contDiffAt_tbSystem (Fin.init I)
      ((by push_cast; ac_rfl : ((j : WithTop ℕ∞) + (k + 1)) = ((j + 1 : ℕ) : WithTop ℕ∞) + k) ▸
        hF)
    rw [contDiffAt_pi]; intro p
    obtain ⟨a | b, rfl⟩ :=
      (finSumFinEquiv.trans (finCongr (tbHeight_succ n j I).symm)).surjective p
    · simp only [Equiv.trans_apply, finCongr_apply]
      rw [show (fun y ↦ tbSystem F I y _) = fun y ↦ tbSystem F (Fin.init I) y a from
        funext fun y ↦ tbSystem_apply_inl F I y a]
      exact ((contDiffAt_pi.mp hG) a).of_le le_self_add
    · simp only [Equiv.trans_apply, finCongr_apply]
      by_cases hi : 1 ≤ I (Fin.last j) ∧ I (Fin.last j) ≤ n
      · obtain ⟨s, hs, t, ht, hmin⟩ := tbSystem_apply_inr_eq_minor F I hi b
        rw [show (fun y ↦ tbSystem F I y _) = fun y ↦ ((jacobianMap
            (tbSystem F (Fin.init I)) y).submatrix (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).det
          from funext hmin]
        exact contDiffAt_matrix_det fun u v ↦
          contDiffAt_jacobianMap_entry le_rfl hG (s.orderEmbOfFin hs u) (t.orderEmbOfFin ht v)
      · exact Fin.elim0 (Fin.cast (by simp [tbStepCount, hi]) b)

/-- Order-embedding identification `s.orderEmbOfFin hs = finCongr hkm` for a full-cardinality
subset `s : Finset (Fin m)` with `s.card = k` and `k = m`. -/
theorem orderEmb_fin_eq_finCongr {m k : ℕ} (hkm : k = m) (s : Finset (Fin m))
    (hs : s.card = k) : (s.orderEmbOfFin hs : Fin k → Fin m) = fun u ↦ finCongr hkm u := by
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
  exact (Finset.orderEmbOfFin_unique hs (fun _ ↦ huniv ▸ Finset.mem_univ _)
    (fun _ _ h ↦ h)).symm

/-- Specialization of `tbSystem` at the empty symbol `(fun _ : Fin 0 ↦ 1)` equals `F`. -/
theorem tbSystem_replicate_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    tbSystem F (fun _ : Fin 0 ↦ 1) = F := by rfl

/-- `tbHeight` for the length-1 symbol `(fun _ : Fin 1 ↦ 1)` equals `n + 1` when `[NeZero n]`. -/
theorem tbHeight_replicate_one (n : ℕ) [NeZero n] : tbHeight n (fun _ : Fin 1 ↦ 1) = n + 1 := by
  simp [tbHeight_succ, tbStepCount_apply, NeZero.ne n]

/-- The single appended component of `tbSystem F (fun _ : Fin 1 ↦ 1)` is `bDet F 1`. -/
theorem tbSystem_replicate_one_inr {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (y : Fin n → ℝ) (b : Fin (tbStepCount n n 1)) :
    tbSystem F (fun _ : Fin 1 ↦ 1) y
        (Fin.cast (tbHeight_succ n 0 (fun _ : Fin 1 ↦ 1)).symm (finSumFinEquiv (Sum.inr b))) =
      bDet F 1 y := by
  obtain ⟨s, hs, t, ht, hmin⟩ :=
    tbSystem_apply_inr_eq_minor F (fun _ : Fin 1 ↦ 1) ⟨le_rfl, NeZero.pos n⟩ b
  have hk : n + 1 - 1 = n := by omega
  have hs_emb := orderEmb_fin_eq_finCongr (by rw [tbHeight_zero]; omega) s hs
  have ht_emb := orderEmb_fin_eq_finCongr hk t ht
  rw [hmin y, bDet_one, show (jacobianMap (tbSystem F (Fin.init fun _ : Fin 1 ↦ 1)) y).submatrix
      (s.orderEmbOfFin hs) (t.orderEmbOfFin ht) =
      (jacobianMap F y).submatrix (finCongr hk) (finCongr hk) from by
    ext u v; simp only [Matrix.submatrix_apply, hs_emb, ht_emb, tbSystem_zero]; rfl,
    Matrix.det_submatrix_equiv_self]

/-- Prefix condition for a Boardman symbol `τ : Fin r → ℕ` of `F` at `x₀`: for every
`j : Fin r`, the Jacobian of `tbSystem F (τ|_j)` has corank `τ j` at `x₀`. -/
def IsBoardmanPrefixAt {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (τ : Fin r → ℕ) : Prop :=
  ∀ j : Fin r,
    matCorank (jacobianMap (tbSystem F (fun k : Fin j.val ↦ τ (Fin.castLE j.isLt.le k))) x₀) =
      τ j

/-- Definitional equation for `Papers.arxiv_2310_14818.IsBoardmanPrefixAt`. -/
theorem isBoardmanPrefixAt_def {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (τ : Fin r → ℕ) : IsBoardmanPrefixAt F x₀ τ ↔ ∀ j : Fin r, matCorank (jacobianMap
      (tbSystem F (fun k : Fin j.val ↦ τ (Fin.castLE j.isLt.le k))) x₀) = τ j := by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.IsBoardmanPrefixAt`. -/
@[simp, grind =] theorem isBoardmanPrefixAt_iff {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (τ : Fin r → ℕ) : IsBoardmanPrefixAt F x₀ τ ↔ ∀ j : Fin r, matCorank
      (jacobianMap (tbSystem F (fun k : Fin j.val ↦ τ (Fin.castLE j.isLt.le k))) x₀) =
        τ j := by rfl

/-- Complete terminating Boardman symbol `τ : Fin r → ℕ` of `F` at `x₀`: every prefix step `j`
has corank `τ j` and the final Jacobian `jacobianMap (tbSystem F τ) x₀` has corank `0`. -/
def HasBoardmanSymbolAt {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (τ : Fin r → ℕ) : Prop :=
  IsBoardmanPrefixAt F x₀ τ ∧ matCorank (jacobianMap (tbSystem F τ) x₀) = 0

/-- Definitional equation for `Papers.arxiv_2310_14818.HasBoardmanSymbolAt`. -/
theorem hasBoardmanSymbolAt_def {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (τ : Fin r → ℕ) : HasBoardmanSymbolAt F x₀ τ ↔
      IsBoardmanPrefixAt F x₀ τ ∧ matCorank (jacobianMap (tbSystem F τ) x₀) = 0 := by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.HasBoardmanSymbolAt`. -/
@[simp, grind =] theorem hasBoardmanSymbolAt_iff {n r : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (τ : Fin r → ℕ) : HasBoardmanSymbolAt F x₀ τ ↔
      IsBoardmanPrefixAt F x₀ τ ∧ matCorank (jacobianMap (tbSystem F τ) x₀) = 0 := by rfl

private theorem matCorank_jacobianMap_tbSystem_le_of_le {n r : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (τ : Fin r → ℕ) :
    ∀ {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r), a ≤ b →
      matCorank (jacobianMap (tbSystem F (fun k : Fin b ↦ τ (Fin.castLE hb k))) x₀) ≤
        matCorank (jacobianMap (tbSystem F (fun k : Fin a ↦ τ (Fin.castLE ha k))) x₀)
  | _, 0, _, _, hab => by cases Nat.eq_zero_of_le_zero hab; exact le_rfl
  | a, b + 1, ha, hb, hab => by
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hb' : b ≤ r := Nat.le_of_succ_le hb
      let I₁ : Fin (b + 1) → ℕ := fun k ↦ τ (Fin.castLE hb k)
      have hr : (jacobianMap (tbSystem F (Fin.init I₁)) x₀).rank ≤
          (jacobianMap (tbSystem F I₁) x₀).rank := by
        rw [show jacobianMap (tbSystem F (Fin.init I₁)) x₀ =
            (jacobianMap (tbSystem F I₁) x₀).submatrix
              (fun k ↦ Fin.cast (tbHeight_succ n b I₁).symm (finSumFinEquiv (Sum.inl k))) id from
          by ext k c; rw [Matrix.submatrix_apply, id_eq, jacobianMap_apply, jacobianMap_apply,
            show (fun y ↦ tbSystem F (Fin.init I₁) y k) = fun y ↦ tbSystem F I₁ y _ from
              funext fun y ↦ (tbSystem_apply_inl F I₁ y k).symm]]
        exact Matrix.rank_submatrix_le _ _ id
      exact le_trans (by simp only [matCorank_apply]; exact Nat.sub_le_sub_left hr n)
        (matCorank_jacobianMap_tbSystem_le_of_le F x₀ τ ha hb' (Nat.le_of_lt_succ hlt))

/-- Boardman prefixes are non-increasing: `a ≤ b → τ b ≤ τ a`. -/
theorem boardmanPrefix_antitone {n r : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    {τ : Fin r → ℕ} (hτ : IsBoardmanPrefixAt F x₀ τ) {a b : Fin r} (hab : a ≤ b) : τ b ≤ τ a := by
  rw [← hτ a, ← hτ b]
  exact matCorank_jacobianMap_tbSystem_le_of_le F x₀ τ a.isLt.le b.isLt.le hab

end ThomBoardmanSystem

/-- Bridge from `HasFullSubrankAt F x₀` to `(jacobianMap F x₀).minRowDeletionRank`. -/
theorem minRowRank_of_full {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (h : HasFullSubrankAt F x₀) :
    (jacobianMap F x₀).minRowDeletionRank = Fintype.card (Fin n) - 1 := by
  rw [hasFullSubrankAt_iff, subrank_def] at h; simpa using h

/-! ### 2. Hyperplane and row-replacement lemmas -/

section HyperplaneAndRowReplacement

/-- `\label{thm:sing}`: if `\mathcal{B}_1(x₀) = 0` and `\mathrm{subrank}\,F(x₀) = n - 1`, then
`\nabla F(x₀)` has corank `1`. -/
theorem corank_one_of_bDet_one_eq_zero_of_hasFullSubrankAt {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hb1 : bDet F 1 x₀ = 0) (hsub : HasFullSubrankAt F x₀) :
    matCorank (jacobianMap F x₀) = 1 := by
  have hr := Matrix.rank_add_one_eq_card_of_minRowDeletionRank_eq (minRowRank_of_full hsub)
    (by rwa [← bDet_one])
  rw [Fintype.card_fin] at hr; rw [matCorank_apply]; omega

/-- `\label{thm:bigspan}`: when `\nabla F(x₀)` and `\nabla (F \backslash^j g)(x₀)` both have
corank `1` and `\mathrm{subrank}\,F(x₀) = n - 1`, their rows span the same `(n - 1)`-dimensional
subspace of `\mathbb{R}^n`. -/
theorem span_row_jacobianMap_updateRow_eq {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} (j : Fin n)
    (hM : matCorank (jacobianMap F x₀) = 1)
    (hMj : matCorank (jacobianMap (fun y ↦ Function.update (F y) j (g y)) x₀) = 1)
    (hsub : HasFullSubrankAt F x₀) :
    Submodule.span ℝ
        (Set.range (jacobianMap (fun y ↦ Function.update (F y) j (g y)) x₀).row) =
      Submodule.span ℝ (Set.range (jacobianMap F x₀).row) := by
  have hdet_of {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : matCorank (jacobianMap G x₀) = 1) :
      (jacobianMap G x₀).det = 0 := by
    by_contra hdet
    have hle : n ≤ (jacobianMap G x₀).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨Function.Embedding.refl (Fin n), Function.Embedding.refl (Fin n), by
          rw [show (jacobianMap G x₀).submatrix (Function.Embedding.refl (Fin n))
            (Function.Embedding.refl (Fin n)) = jacobianMap G x₀ from by ext; rfl]
          exact hdet⟩
    rw [matCorank_apply] at h; have := NeZero.pos n; omega
  have hdetM := hdet_of hM; have hdetMj := hdet_of hMj; have hmin := minRowRank_of_full hsub
  rw [jacobianMap_updateRow] at hdetMj ⊢
  have hv := (Matrix.det_updateRow_eq_zero_iff_mem_span_row hmin hdetM j _).mp hdetMj
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    by_cases hij : i = j
    · subst hij
      rwa [show ((jacobianMap F x₀).updateRow i _).row i =
        fun c ↦ fderiv ℝ g x₀ (Pi.single c 1) from funext fun c ↦ by simp [Matrix.row_apply]]
    · exact Submodule.subset_span ⟨i, funext fun c ↦ by simp [Matrix.row_apply, hij]⟩
  · rw [← Matrix.span_row_ne_eq_span_row hmin hdetM j, Submodule.span_le]
    rintro _ ⟨⟨i, hij⟩, rfl⟩
    exact Submodule.subset_span ⟨i, funext fun c ↦ by simp [Matrix.row_apply, hij]⟩

/-- Repaired `\label{thm:Br}`: under full subrank and `\mathcal{B}_1(x₀) = 0`, vanishing of
`\mathcal{B}_{2,j}(x₀)` for some `j` implies `\mathcal{B}_{2,k}(x₀) = 0` for all `k`. -/
theorem bDetSeq_one_eq_zero_forall_of_exists {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hsub : HasFullSubrankAt F x₀) (hb1 : bDet F 1 x₀ = 0)
    (hex : ∃ j : Fin n, bDetSeq F ![j] x₀ = 0) :
    ∀ k : Fin n, bDetSeq F ![k] x₀ = 0 := by
  have hrew (i : Fin n) : bDetSeq F ![i] x₀ =
      ((jacobianMap F x₀).updateRow i (fun c ↦ fderiv ℝ (bDet F 1) x₀ (Pi.single c 1))).det := by
    rw [bDetSeq_succ_eq_updateRow, show bDetSeq F (Fin.init ![i]) = bDet F 1 from
      funext fun y ↦ by rw [bDetSeq_zero, bDet_one]]; rfl
  obtain ⟨j, hj⟩ := hex; intro k; rw [hrew k]
  exact (Matrix.det_updateRow_eq_zero_iff_forall (minRowRank_of_full hsub)
    (by rwa [← bDet_one]) j _).mp (hrew j ▸ hj) k

end HyperplaneAndRowReplacement

/-! ### 3. Adjugate directional derivations and vanishing-order filtration -/

section DerivationAndVanishingOrder

/-- Column `k` of `(jacobianMap F y).adjugate`. -/
noncomputable def adjugateCol {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n)
    (y : Fin n → ℝ) (i : Fin n) : ℝ := (jacobianMap F y).adjugate i k

/-- Definitional equation for `Papers.arxiv_2310_14818.adjugateCol`. -/
theorem adjugateCol_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n) (y : Fin n → ℝ) :
    adjugateCol F k y = fun i ↦ (jacobianMap F y).adjugate i k := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.adjugateCol`. -/
@[simp, grind =] theorem adjugateCol_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n)
    (y : Fin n → ℝ) (i : Fin n) : adjugateCol F k y i = (jacobianMap F y).adjugate i k := by rfl

/-- Directional derivation `v(y) ⬝ᵥ ∇g(y)` along a vector field `v` on `ℝ^n`. -/
noncomputable def vecDerivOp {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) : ℝ := v y ⬝ᵥ fun j ↦ fderiv ℝ g y (Pi.single j 1)

/-- Definitional equation for `Papers.arxiv_2310_14818.vecDerivOp`. -/
theorem vecDerivOp_def {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) : vecDerivOp v g y = v y ⬝ᵥ fun j ↦ fderiv ℝ g y (Pi.single j 1) := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.vecDerivOp`. -/
@[simp, grind =] theorem vecDerivOp_apply {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    vecDerivOp v g y = v y ⬝ᵥ fun j ↦ fderiv ℝ g y (Pi.single j 1) := by rfl

/-- Adjugate directional derivation `D_k g(y) = (adjugateCol F k y) ⬝ᵥ ∇g(y)`. -/
noncomputable def dirDeriv {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n)
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ := vecDerivOp (adjugateCol F k) g y

/-- Definitional equation for `Papers.arxiv_2310_14818.dirDeriv`. -/
theorem dirDeriv_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n) (g : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) : dirDeriv F k g y = vecDerivOp (adjugateCol F k) g y := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.dirDeriv`. -/
@[simp, grind =] theorem dirDeriv_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (k : Fin n)
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    dirDeriv F k g y = adjugateCol F k y ⬝ᵥ fun j ↦ fderiv ℝ g y (Pi.single j 1) := by rfl

/-- Canonical `k = 0` adjugate directional derivation `D₀ g(y) = dirDeriv F 0 g y`. -/
noncomputable def dirDerivZero {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ := dirDeriv F 0 g y

/-- Definitional equation for `Papers.arxiv_2310_14818.dirDerivZero`. -/
theorem dirDerivZero_def {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : dirDerivZero F g y = dirDeriv F 0 g y := by rfl

/-- Evaluation formula for `Papers.arxiv_2310_14818.dirDerivZero`. -/
@[simp, grind =] theorem dirDerivZero_apply {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    dirDerivZero F g y = adjugateCol F 0 y ⬝ᵥ fun j ↦ fderiv ℝ g y (Pi.single j 1) := by rfl

/-- Functional identification `dirDerivZero F = vecDerivOp (adjugateCol F 0)`. -/
theorem dirDerivZero_eq_vecDerivOp {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    dirDerivZero F = vecDerivOp (adjugateCol F 0) := by
  ext g y; rw [dirDerivZero_def, dirDeriv_def]

/-- `g` vanishes to `D₀`-order `s` at `x₀` iff `(dirDerivZero F)^[a] g x₀ = 0` for all `a < s`. -/
def VanishesOrder {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (s : ℕ)
    (g : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) : Prop :=
  ∀ a : ℕ, a < s → (dirDerivZero F)^[a] g x₀ = 0

/-- Definitional equation for `Papers.arxiv_2310_14818.VanishesOrder`. -/
theorem vanishesOrder_def {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) (s : ℕ)
    (g : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) :
    VanishesOrder F s g x₀ ↔ ∀ a : ℕ, a < s → (dirDerivZero F)^[a] g x₀ = 0 := by rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_14818.VanishesOrder`. -/
@[simp, grind =] theorem vanishesOrder_iff {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (s : ℕ) (g : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ) :
    VanishesOrder F s g x₀ ↔ ∀ a : ℕ, a < s → (dirDerivZero F)^[a] g x₀ = 0 := by rfl

private theorem contDiffAt_matrix_adjugate_entry {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x₀ : E}
    {k : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ k (fun y ↦ M y i j) x₀) (i j : ι) :
    ContDiffAt ℝ k (fun y ↦ (M y).adjugate i j) x₀ := by
  rw [show (fun y ↦ (M y).adjugate i j) = fun y ↦ ((M y).updateRow j (Pi.single i 1)).det from
    funext fun y ↦ by simpa [dotProduct_single] using
      (Matrix.det_updateRow_eq_dotProduct_adjugate_col (M y) j (Pi.single i 1)).symm]
  exact contDiffAt_matrix_det fun r c ↦ by
    by_cases hr : r = j
    · subst hr; simpa [Matrix.updateRow_self] using contDiffAt_const
    · simpa [Matrix.updateRow_ne hr] using hM r c

/-- Local `C^k` regularity propagation for `adjugateCol F j`. -/
theorem contDiffAt_adjugateCol {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {k N : WithTop ℕ∞} (hk : k + 1 ≤ N) (hF : ContDiffAt ℝ N F x₀)
    (j : Fin n) : ContDiffAt ℝ k (adjugateCol F j) x₀ :=
  contDiffAt_pi.mpr fun i ↦
    contDiffAt_matrix_adjugate_entry (fun r c ↦ contDiffAt_jacobianMap_entry hk hF r c) i j

/-- Agreement of `vecDerivOp v g y` with the Fréchet derivative `fderiv ℝ g y (v y)`. -/
theorem vecDerivOp_eq_fderiv {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : vecDerivOp v g y = fderiv ℝ g y (v y) := by
  conv_rhs => rw [show v y = ∑ j : Fin n, v y j • Pi.single j (1 : ℝ) from by
    ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp only [vecDerivOp_apply, dotProduct, map_smul, smul_eq_mul]

/-- Local `C^k` regularity of `vecDerivOp v g` from `C^k` regularity of `v` and `C^{k + 1}`
regularity of `g`. -/
theorem contDiffAt_vecDerivOp {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} {k : WithTop ℕ∞}
    (hv : ContDiffAt ℝ k v x₀) (hg : ContDiffAt ℝ (k + 1) g x₀) :
    ContDiffAt ℝ k (vecDerivOp v g) x₀ := by
  rw [show vecDerivOp v g = fun y ↦ ∑ j : Fin n, v y j * fderiv ℝ g y (Pi.single j 1) from
    funext fun y ↦ by simp [vecDerivOp_apply, dotProduct]]
  exact ContDiffAt.sum fun j _ ↦
    ((contDiffAt_pi.mp hv) j).mul ((hg.fderiv_right le_rfl).clm_apply contDiffAt_const)

/-- Local germ congruence for iterates `(vecDerivOp v)^[a]`. -/
theorem iterate_vecDerivOp_congr {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ (a : ℕ) {g₁ g₂ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}, g₁ =ᶠ[𝓝 x₀] g₂ →
      (vecDerivOp v)^[a] g₁ =ᶠ[𝓝 x₀] (vecDerivOp v)^[a] g₂
  | 0, _, _, _, h => h
  | a + 1, _, _, _, h => by
    simp only [Function.iterate_succ_apply]
    refine iterate_vecDerivOp_congr v a ?_
    filter_upwards [h.eventually_nhds] with y hy
    simp only [vecDerivOp_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Filter.EventuallyEq.fderiv_eq hy]

/-- Eventual differentiability near `x₀` from `C^m` regularity (`1 ≤ m`) at `x₀`. -/
theorem contDiffAt_eventually_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    {m : ℕ} (hm : 1 ≤ m) (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f x₀) :
    ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y := by
  filter_upwards [hf.eventually (by simp)] with y hy
  exact hy.differentiableAt (by exact_mod_cast Nat.ne_of_gt hm)

/-- Iterates `(vecDerivOp v)^[a]` preserve the zero function. -/
theorem iterate_vecDerivOp_zero {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ a : ℕ, (vecDerivOp v)^[a] (0 : (Fin n → ℝ) → ℝ) = 0
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply,
      show vecDerivOp v (0 : (Fin n → ℝ) → ℝ) = 0 from funext fun _ ↦ by simp [vecDerivOp_apply],
      iterate_vecDerivOp_zero]

private theorem iterate_vecDerivOp_neg {n : ℕ} (v : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ (a : ℕ) (g : (Fin n → ℝ) → ℝ), (vecDerivOp v)^[a] (-g) = -((vecDerivOp v)^[a] g)
  | 0, _ => rfl
  | a + 1, g => by
    simp only [Function.iterate_succ_apply]
    rw [show vecDerivOp v (-g) = -vecDerivOp v g from
        funext fun _ ↦ by simp [vecDerivOp_apply, dotProduct, fderiv_neg],
      iterate_vecDerivOp_neg]

private theorem iterate_vecDerivOp_add {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)} :
    ∀ {a : ℕ} {g₁ g₂ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ},
      ContDiffAt ℝ (a : WithTop ℕ∞) v x₀ → ContDiffAt ℝ (a : WithTop ℕ∞) g₁ x₀ →
      ContDiffAt ℝ (a : WithTop ℕ∞) g₂ x₀ →
      (vecDerivOp v)^[a] (g₁ + g₂) x₀ = (vecDerivOp v)^[a] g₁ x₀ + (vecDerivOp v)^[a] g₂ x₀
  | 0, _, _, _, _, _, _ => rfl
  | a + 1, g₁, g₂, x₀, hv, hg₁, hg₂ => by
    have hev : vecDerivOp v (g₁ + g₂) =ᶠ[𝓝 x₀] vecDerivOp v g₁ + vecDerivOp v g₂ := by
      filter_upwards [contDiffAt_eventually_differentiableAt (Nat.succ_pos a) hg₁,
        contDiffAt_eventually_differentiableAt (Nat.succ_pos a) hg₂] with y hy₁ hy₂
      rw [Pi.add_apply, vecDerivOp_eq_fderiv, vecDerivOp_eq_fderiv, vecDerivOp_eq_fderiv,
        fderiv_add hy₁ hy₂]; rfl
    have hv' : ContDiffAt ℝ (a : WithTop ℕ∞) v x₀ := hv.of_le (by norm_cast; exact Nat.le_succ a)
    simpa only [Function.iterate_succ_apply] using
      (iterate_vecDerivOp_congr v a hev).eq_of_nhds.trans
        (iterate_vecDerivOp_add hv' (contDiffAt_vecDerivOp hv' (by simpa [add_comm] using hg₁))
          (contDiffAt_vecDerivOp hv' (by simpa [add_comm] using hg₂)))

/-- Subtraction linearity of `(vecDerivOp v)^[a]` at `x₀` for `C^a` arguments. -/
theorem iterate_vecDerivOp_sub {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)} {a : ℕ}
    {g₁ g₂ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} (hv : ContDiffAt ℝ (a : WithTop ℕ∞) v x₀)
    (hg₁ : ContDiffAt ℝ (a : WithTop ℕ∞) g₁ x₀) (hg₂ : ContDiffAt ℝ (a : WithTop ℕ∞) g₂ x₀) :
    (vecDerivOp v)^[a] (g₁ - g₂) x₀ = (vecDerivOp v)^[a] g₁ x₀ - (vecDerivOp v)^[a] g₂ x₀ := by
  have hneg : ContDiffAt ℝ (a : WithTop ℕ∞) (-g₂) x₀ := hg₂.neg
  rw [sub_eq_add_neg, iterate_vecDerivOp_add hv hg₁ hneg, iterate_vecDerivOp_neg,
    Pi.neg_apply, sub_eq_add_neg]

/-- Finite-sum linearity of `(vecDerivOp v)^[a]` at `x₀` for `C^a` summands. -/
theorem iterate_vecDerivOp_finset_sum {n : ℕ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {ι : Type*} (s : Finset ι) {a : ℕ} {f : ι → (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hv : ContDiffAt ℝ (a : WithTop ℕ∞) v x₀)
    (hf : ∀ p ∈ s, ContDiffAt ℝ (a : WithTop ℕ∞) (f p) x₀) :
    (vecDerivOp v)^[a] (fun y ↦ ∑ p ∈ s, f p y) x₀ = ∑ p ∈ s, (vecDerivOp v)^[a] (f p) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, show (fun _ ↦ (0 : ℝ)) = 0 from rfl,
      iterate_vecDerivOp_zero, Pi.zero_apply]
  | @insert p s hp ih =>
    have hf_s := fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    rw [show (fun y ↦ ∑ q ∈ insert p s, f q y) = f p + fun y ↦ ∑ q ∈ s, f q y from
        funext fun y ↦ Finset.sum_insert hp,
      iterate_vecDerivOp_add hv (hf p (Finset.mem_insert_self p s)) (ContDiffAt.sum hf_s),
      ih hf_s, Finset.sum_insert hp]

private theorem iterate_vecDerivOp_mul_eq_mul_of_vanishes {n : ℕ}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} :
    ∀ {a : ℕ} {μ g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ},
      ContDiffAt ℝ (a : WithTop ℕ∞) v x₀ → ContDiffAt ℝ (a : WithTop ℕ∞) μ x₀ →
      ContDiffAt ℝ (a : WithTop ℕ∞) g x₀ → (∀ b < a, (vecDerivOp v)^[b] g x₀ = 0) →
      (vecDerivOp v)^[a] (fun y ↦ μ y * g y) x₀ = μ x₀ * (vecDerivOp v)^[a] g x₀
  | 0, _, _, _, _, _, _, _ => rfl
  | a + 1, μ, g, x₀, hv, hμ, hg, hvan => by
    have hv' : ContDiffAt ℝ (a : WithTop ℕ∞) v x₀ := hv.of_le (by norm_cast; exact Nat.le_succ a)
    have hμ' : ContDiffAt ℝ (a : WithTop ℕ∞) μ x₀ := hμ.of_le (by norm_cast; exact Nat.le_succ a)
    have hg' : ContDiffAt ℝ (a : WithTop ℕ∞) g x₀ := hg.of_le (by norm_cast; exact Nat.le_succ a)
    have hDμ := contDiffAt_vecDerivOp hv' (by simpa [add_comm] using hμ)
    have hDg := contDiffAt_vecDerivOp hv' (by simpa [add_comm] using hg)
    have hmul : vecDerivOp v (μ * g) =ᶠ[𝓝 x₀]
        (fun y ↦ μ y * vecDerivOp v g y) + (fun y ↦ vecDerivOp v μ y * g y) := by
      filter_upwards [contDiffAt_eventually_differentiableAt (Nat.succ_pos a) hμ,
        contDiffAt_eventually_differentiableAt (Nat.succ_pos a) hg] with y hyμ hyg
      simp only [Pi.add_apply, vecDerivOp_eq_fderiv, fderiv_mul hyμ hyg, add_apply, smul_apply,
        smul_eq_mul]; ring
    simp only [Function.iterate_succ_apply]
    rw [show (fun y ↦ μ y * g y) = μ * g from rfl,
      (iterate_vecDerivOp_congr v a hmul).eq_of_nhds,
      iterate_vecDerivOp_add hv' (hμ'.mul hDg) (hDμ.mul hg'),
      iterate_vecDerivOp_mul_eq_mul_of_vanishes hv' hμ' hDg (fun b hb ↦ by
        simpa only [← Function.iterate_succ_apply] using hvan (b + 1) (Nat.succ_lt_succ hb)),
      iterate_vecDerivOp_mul_eq_mul_of_vanishes hv' hDμ hg'
        (fun b hb ↦ hvan b (Nat.lt_succ_of_lt hb)),
      hvan a (Nat.lt_succ_self a), mul_zero, add_zero]

/-- Leibniz vanishing rule: if `(vecDerivOp v)^[b] g x₀ = 0` for all `b ≤ a`, then
`(vecDerivOp v)^[a] (φ * g) x₀ = 0`. -/
theorem iterate_vecDerivOp_mul_eq_zero_of_vanishes {n : ℕ}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} {a : ℕ} {φ g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hv : ContDiffAt ℝ (a : WithTop ℕ∞) v x₀) (hφ : ContDiffAt ℝ (a : WithTop ℕ∞) φ x₀)
    (hg : ContDiffAt ℝ (a : WithTop ℕ∞) g x₀) (hvan : ∀ b ≤ a, (vecDerivOp v)^[b] g x₀ = 0) :
    (vecDerivOp v)^[a] (fun y ↦ φ y * g y) x₀ = 0 := by
  rw [iterate_vecDerivOp_mul_eq_mul_of_vanishes hv hφ hg fun b hb ↦ hvan b hb.le,
    hvan a le_rfl, mul_zero]

/-- Recursive derivation step `bDet F (i + 1) = dirDerivZero F (bDet F i)`. -/
theorem bDet_succ_eq_dirDerivZero {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ))
    (i : ℕ) : bDet F (i + 1) = dirDerivZero F (bDet F i) := by
  ext y; rw [bDet_succ_eq_dotProduct_adjugate, dirDerivZero_apply, adjugateCol_def]

/-- Iteration identity `bDet F (m + 1) = (dirDerivZero F)^[m] (bDet F 1)`. -/
theorem bDet_succ_eq_iterate_dirDerivZero {n : ℕ} [NeZero n] (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ m : ℕ, bDet F (m + 1) = (dirDerivZero F)^[m] (bDet F 1)
  | 0 => rfl
  | m + 1 => by
    rw [bDet_succ_eq_dirDerivZero, bDet_succ_eq_iterate_dirDerivZero F m]
    exact (Function.iterate_succ_apply' (dirDerivZero F) m (bDet F 1)).symm

/-- Equivalence between vanishing of `\mathcal{B}_1, \dots, \mathcal{B}_r` at `x₀` and
`VanishesOrder F r (bDet F 1) x₀`. -/
theorem bDet_eq_zero_iff_vanishesOrder {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {r : ℕ} :
    (∀ i : ℕ, 1 ≤ i → i ≤ r → bDet F i x₀ = 0) ↔ VanishesOrder F r (bDet F 1) x₀ := by
  rw [vanishesOrder_iff]
  refine ⟨fun h a ha ↦ by
      rw [← bDet_succ_eq_iterate_dirDerivZero]; exact h (a + 1) (Nat.succ_pos a) ha,
    fun h i hi1 hir ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi1)
  rw [bDet_succ_eq_iterate_dirDerivZero]; exact h a hir

private theorem exists_nhds_dirDeriv_eq_mul_dirDerivZero_add {n : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {N : ℕ}
    (hF : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) F x₀)
    (hsub : HasFullSubrankAt F x₀) (hb1 : bDet F 1 x₀ = 0) :
    ∃ (μ : Fin n → (Fin n → ℝ) → ℝ) (u : Fin n → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ k, ContDiffAt ℝ (N : WithTop ℕ∞) (μ k) x₀) ∧
      (∀ k, ContDiffAt ℝ (N : WithTop ℕ∞) (u k) x₀) ∧ (∀ k, μ k x₀ ≠ 0) ∧
      (∀ (k : Fin n) (g : (Fin n → ℝ) → ℝ), dirDeriv F k g =ᶠ[𝓝 x₀]
        fun y ↦ μ k y * dirDerivZero F g y + bDet F 1 y * vecDerivOp (u k) g y) := by
  obtain ⟨w, hw⟩ := Matrix.exists_dotProduct_adjugate_col_ne_zero (minRowRank_of_full hsub)
    (by rwa [← bDet_one])
  let J : (Fin n → ℝ) → ℝ := fun y ↦ ((jacobianMap F y).updateRow 0 w).det
  have hJ0 : J x₀ ≠ 0 := by
    simpa only [J, Matrix.det_updateRow_eq_dotProduct_adjugate_col, dotProduct_comm] using hw 0
  have hupd_cd : ∀ i j, ContDiffAt ℝ (N : WithTop ℕ∞)
      (fun y ↦ ((jacobianMap F y).updateRow 0 w) i j) x₀ := fun i j ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [Matrix.updateRow_self] using contDiffAt_const
    · simpa [Matrix.updateRow_ne hi] using contDiffAt_jacobianMap_entry (by norm_cast) hF i j
  have hJ_cd : ContDiffAt ℝ (N : WithTop ℕ∞) J x₀ := contDiffAt_matrix_det hupd_cd
  let μ : Fin n → (Fin n → ℝ) → ℝ := fun k y ↦ (w ⬝ᵥ adjugateCol F k y) / J y
  let u : Fin n → (Fin n → ℝ) → (Fin n → ℝ) := fun k y i ↦
    if k = 0 then 0 else ((jacobianMap F y).updateRow 0 w).adjugate i k / J y
  refine ⟨μ, u, fun k ↦ (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
      ((contDiffAt_pi.mp (contDiffAt_adjugateCol (by norm_cast) hF k)) i)).div hJ_cd hJ0,
    fun k ↦ contDiffAt_pi.mpr fun i ↦ ?_, fun k ↦ div_ne_zero (hw k) hJ0, fun k g ↦ ?_⟩
  · by_cases hk : k = 0
    · simp [u, hk, contDiffAt_const]
    · have hdiv : ContDiffAt ℝ (N : WithTop ℕ∞)
          (fun y ↦ ((jacobianMap F y).updateRow 0 w).adjugate i k / J y) x₀ :=
        (contDiffAt_matrix_adjugate_entry hupd_cd i k).div hJ_cd hJ0
      simpa [u, hk] using hdiv
  · filter_upwards [hJ_cd.continuousAt.eventually_ne hJ0] with y hy
    have hcol : adjugateCol F k y = μ k y • adjugateCol F 0 y + bDet F 1 y • u k y := by
      by_cases hk : k = 0
      · subst hk
        have hw0 : w ⬝ᵥ adjugateCol F 0 y = J y := by
          simp [J, adjugateCol_def, Matrix.det_updateRow_eq_dotProduct_adjugate_col,
            dotProduct_comm]
        simp [μ, hw0, div_self hy, show u 0 y = 0 from funext fun _ ↦ by simp [u]]
      · ext i
        have hexi := congrFun (Matrix.det_updateRow_smul_adjugate_col_eq (jacobianMap F y) hk w) i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hexi ⊢
        refine mul_left_cancel₀ hy ?_
        have hμ_eq : J y * μ k y = w ⬝ᵥ (fun r ↦ (jacobianMap F y).adjugate r k) :=
          mul_div_cancel₀ _ hy
        have hu_eq : J y * u k y i = ((jacobianMap F y).updateRow 0 w).adjugate i k := by
          simp only [u, hk, ↓reduceIte]; exact mul_div_cancel₀ _ hy
        have hcalc : J y * adjugateCol F k y i =
            (J y * μ k y) * adjugateCol F 0 y i + bDet F 1 y * (J y * u k y i) := by
          simpa [hμ_eq, hu_eq, bDet_one, adjugateCol_apply] using hexi
        linarith
    simp only [dirDeriv_apply, dirDerivZero_apply, vecDerivOp_apply, hcol, add_dotProduct,
      smul_dotProduct, smul_eq_mul]

private theorem iterate_dirDerivZero_bDetSeq_of_decomp {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    {μ : Fin n → (Fin n → ℝ) → ℝ} {u : Fin n → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F x₀)
    (hμ : ∀ k, ContDiffAt ℝ (r : WithTop ℕ∞) (μ k) x₀)
    (hu : ∀ k, ContDiffAt ℝ (r : WithTop ℕ∞) (u k) x₀)
    (hdec : ∀ (k : Fin n) (g : (Fin n → ℝ) → ℝ), dirDeriv F k g =ᶠ[𝓝 x₀]
      fun y ↦ μ k y * dirDerivZero F g y + bDet F 1 y * vecDerivOp (u k) g y)
    (hvan : VanishesOrder F r (bDet F 1) x₀) :
    ∀ {m : ℕ} (K : Fin m → Fin n) {a : ℕ}, a + m ≤ r →
      (dirDerivZero F)^[a] (bDetSeq F K) x₀ =
        (∏ t : Fin m, μ (K t) x₀) * (dirDerivZero F)^[a + m] (bDet F 1) x₀
  | 0, K, a, _ => by simp [show bDetSeq F K = bDet F 1 from
      funext fun y ↦ by rw [bDetSeq_zero, bDet_one]]
  | m + 1, K, a, ham => by
    let k := K (Fin.last m); let K' := Fin.init K
    have hev : bDetSeq F K =ᶠ[𝓝 x₀] (fun y ↦ μ k y * dirDerivZero F (bDetSeq F K') y) +
        (fun y ↦ bDet F 1 y * vecDerivOp (u k) (bDetSeq F K') y) :=
      (funext fun y ↦ by rw [bDetSeq_succ_eq_dotProduct_adjugate, dirDeriv_apply,
        adjugateCol_def] : bDetSeq F K = dirDeriv F k (bDetSeq F K')) ▸ hdec k (bDetSeq F K')
    have hc₀ := contDiffAt_adjugateCol (k := (a : WithTop ℕ∞)) (by norm_cast; omega) hF 0
    have hμk := (hμ k).of_le (by norm_cast; omega : (a : WithTop ℕ∞) ≤ (r : WithTop ℕ∞))
    have huk := (hu k).of_le (by norm_cast; omega : (a : WithTop ℕ∞) ≤ (r : WithTop ℕ∞))
    have hK' := contDiffAt_bDetSeq (K := K') (k := ((a + 1 : ℕ) : WithTop ℕ∞))
      (by norm_cast; omega) hF
    have hB1 := contDiffAt_bDet (i := 1) (k := (a : WithTop ℕ∞)) (by norm_cast; omega) hF
    have hD0K' : ContDiffAt ℝ (a : WithTop ℕ∞) (dirDerivZero F (bDetSeq F K')) x₀ :=
      dirDerivZero_eq_vecDerivOp F ▸ contDiffAt_vecDerivOp hc₀ hK'
    have huK' := contDiffAt_vecDerivOp huk hK'
    have hterm2 : (dirDerivZero F)^[a]
        (fun y ↦ bDet F 1 y * vecDerivOp (u k) (bDetSeq F K') y) x₀ = 0 := by
      rw [dirDerivZero_eq_vecDerivOp,
        show (fun y ↦ bDet F 1 y * vecDerivOp (u k) (bDetSeq F K') y) =
          fun y ↦ vecDerivOp (u k) (bDetSeq F K') y * bDet F 1 y from funext fun _ ↦ mul_comm _ _]
      exact iterate_vecDerivOp_mul_eq_zero_of_vanishes hc₀ huK' hB1 fun b hb ↦ by
        rw [← dirDerivZero_eq_vecDerivOp]; exact hvan b (by omega)
    have hterm1 : (dirDerivZero F)^[a] (fun y ↦ μ k y * dirDerivZero F (bDetSeq F K') y) x₀ =
        μ k x₀ * (dirDerivZero F)^[a] (dirDerivZero F (bDetSeq F K')) x₀ := by
      rw [dirDerivZero_eq_vecDerivOp F]
      exact iterate_vecDerivOp_mul_eq_mul_of_vanishes hc₀ hμk
        (dirDerivZero_eq_vecDerivOp F ▸ hD0K') fun b hb ↦ by
        rw [← dirDerivZero_eq_vecDerivOp F, ← Function.iterate_succ_apply,
          iterate_dirDerivZero_bDetSeq_of_decomp hF hμ hu hdec hvan K' (a := b + 1) (by omega),
          hvan (b + 1 + m) (by omega), mul_zero]
    rw [dirDerivZero_eq_vecDerivOp F,
      (iterate_vecDerivOp_congr (adjugateCol F 0) a hev).eq_of_nhds,
      iterate_vecDerivOp_add hc₀ (hμk.mul hD0K') (hB1.mul huK'),
      ← dirDerivZero_eq_vecDerivOp F, hterm1, hterm2, add_zero, ← Function.iterate_succ_apply,
      iterate_dirDerivZero_bDetSeq_of_decomp hF hμ hu hdec hvan K' (a := a + 1) (by omega),
      Fin.prod_univ_castSucc (fun t ↦ μ (K t) x₀), show a + 1 + m = a + (m + 1) by omega]
    dsimp only [K', Fin.init]; ring

/-- `\label{thm:Brall}`: if `\mathcal{B}_1(x₀) = \dots = \mathcal{B}_r(x₀) = 0` and
`\mathrm{subrank}\,F(x₀) = n - 1`, then `\mathcal{B}_{m+1, K}(x₀) = 0` for all `m < r` and
`K : Fin m → Fin n`. -/
theorem bDetSeq_eq_zero_of_forall_bDet_eq_zero {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F x₀) (hsub : HasFullSubrankAt F x₀)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet F i x₀ = 0) {m : ℕ} (hm : m < r) (K : Fin m → Fin n) :
    bDetSeq F K x₀ = 0 := by
  have hvan : VanishesOrder F r (bDet F 1) x₀ := bDet_eq_zero_iff_vanishesOrder.mp hB
  obtain ⟨μ, u, hμ, hu, _, hdec⟩ := exists_nhds_dirDeriv_eq_mul_dirDerivZero_add (N := r) hF hsub
    (hB 1 le_rfl (Nat.lt_of_le_of_lt (Nat.zero_le m) hm))
  have hseq := iterate_dirDerivZero_bDetSeq_of_decomp hF hμ hu hdec hvan K (a := 0) (by omega)
  simp only [Function.iterate_zero_apply, zero_add] at hseq; rw [hseq, hvan m hm, mul_zero]

/-- If `\mathcal{B}_1(x₀) = \dots = \mathcal{B}_r(x₀) = 0` and `\mathrm{subrank}\,F(x₀) = n - 1`,
every order-`(r + 1)` determinant `\mathcal{B}_{r+1, K}(x₀)` vanishes iff
`\mathcal{B}_{r+1}(x₀) = 0`. -/
theorem bDetSeq_eq_zero_iff_bDet_succ_eq_zero {n r : ℕ} [NeZero n]
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hF : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) F x₀) (hsub : 1 ≤ r → HasFullSubrankAt F x₀)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ r → bDet F i x₀ = 0) (K : Fin r → Fin n) :
    bDetSeq F K x₀ = 0 ↔ bDet F (r + 1) x₀ = 0 := by
  cases r with
  | zero => rw [bDetSeq_zero, bDet_one]
  | succ r' =>
    have hvan : VanishesOrder F (r' + 1) (bDet F 1) x₀ := bDet_eq_zero_iff_vanishesOrder.mp hB
    obtain ⟨μ, u, hμ, hu, hμ0, hdec⟩ := exists_nhds_dirDeriv_eq_mul_dirDerivZero_add (N := r' + 1)
      hF (hsub (Nat.succ_pos r')) (hB 1 le_rfl (Nat.succ_pos r'))
    have hseq :=
      iterate_dirDerivZero_bDetSeq_of_decomp hF hμ hu hdec hvan K (a := 0) (by omega)
    simp only [Function.iterate_zero_apply, zero_add, ← bDet_succ_eq_iterate_dirDerivZero] at hseq
    rw [hseq]; exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hμ0 (K t))

end DerivationAndVanishingOrder

end Papers.arxiv_2310_14818
