module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_10940.FiltrationHierarchy
public import TauCeti.Algebra.Star.StarPolynomial

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Fin.VecNotation

/-!
# The Canonical Star-Polynomial Hierarchy and Reduced Density Matrices

Section 4 Part 1 (`\label{sec:4}`, lines 150-191, Equations 11-16 and `\label{above}`) and
hierarchy-level observable factorization in Section 5 (`\label{sec:5}`, lines 227-238) of
Michael H. Updike and Joshua W. Burby, *A BBGKY-like Hierarchy for Quantum Field Theories*,
`arXiv:2310.10940v1`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_10940.opWord`, `Papers.arxiv_2310_10940.opPolySubmodule`,
  `Papers.arxiv_2310_10940.ladderPolySubspace`,
  `Papers.arxiv_2310_10940.ladderLieFiltration`,
  `Papers.arxiv_2310_10940.ladderOperatorFiltration`: star-polynomial subspaces `B_{k+1}` via
  `TauCeti.StarPolynomial`, `StarAlgebra.adjoin` characterization, scalar annihilation,
  `LieFiltration` and `OperatorFiltration` constructions, plus
  `erratum_ladderPolySubspace_not_always_dense`.
- `Papers.arxiv_2310_10940.bosonic_ccr_normal_ordering`,
  `Papers.arxiv_2310_10940.normalOrderedMonomial`,
  `Papers.arxiv_2310_10940.normalOrderedSubmodule`,
  `Papers.arxiv_2310_10940.IsNormalOrderable`,
  `Papers.arxiv_2310_10940.exists_qubit_canonicalHierarchy_witness`: universal algebraic CCR
  normal-ordering theorem, bounded normal-orderability predicate, and joint qubit witness.
- `Papers.arxiv_2310_10940.reducedDensityMatrix`, `Papers.arxiv_2310_10940.RDMLevelData`,
  `Papers.arxiv_2310_10940.rdmEncoding`, `Papers.arxiv_2310_10940.rdmEncoding_injective`,
  `Papers.arxiv_2310_10940.rdmCrossLevelTerm`,
  `Papers.arxiv_2310_10940.rdmCrossLevelTerm_eq_neg_I_trace_commutator`,
  `Papers.arxiv_2310_10940.canonical_b5_rdm_hierarchy_evolution`: reduced density matrices
  `Γ^{(m,n)}` (Eq. 12), injective linear encoding `ε_k`, Eq. (16), and Eq. (13).
- `Papers.arxiv_2310_10940.zeroTruncatedB5RHS`,
  `Papers.arxiv_2310_10940.erratum_printed_zero_truncation_level_mismatch`,
  `Papers.arxiv_2310_10940.meanFieldClusterRDM`,
  `Papers.arxiv_2310_10940.meanFieldClusterRDM_mixed_state_discrepancy`,
  `Papers.arxiv_2310_10940.energyDensity_factors_through_gamma5`,
  `Papers.arxiv_2310_10940.freeEnergyDensity_factors_through_gamma3`: repaired zero-truncation
  and mismatch witness, mean-field cluster expansion, and Section 5 factorization.

## Formalization Notes

1. **Unconditional density of `B_{k+1}` (line 151-155)**: `⋃_k B_k` is dense in `𝔤` only when
   `StarAlgebra.adjoin ℂ (Set.range X)` is dense (`erratum_ladderPolySubspace_not_always_dense`).
2. **Copy-paste index errors in zero-truncation (lines 166-176)**: printed lines mix `ε_i`,
   `ε_{N-2}^{-1}(Γ_2)`, `ε_N^{-1}(Γ_2)`, `ε_4^{-1}`, `H_{N-2}`, and duplicate `∂_t Γ_{N-3}`,
   repaired in `zeroTruncatedB5RHS` (`erratum_printed_zero_truncation_level_mismatch`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10940

open ContinuousLinearMap (adjoint)
open InnerProductSpace PaperLib.OperatorIdeal TauCeti
open scoped ComplexOrder InnerProductSpace

universe u v w

/-! ### 1. Star-Polynomial Operator Subspaces and `B_{k+1}` Filtration -/

section StarPolyFiltration

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Product of a word of generators `X α` (`(α, false)`) and adjoints `(X α)†` (`(α, true)`). -/
def opWord (X : ι → (H →L[ℂ] H)) (w : List (ι × Bool)) : H →L[ℂ] H :=
  (w.map (TauCeti.StarPolynomial.withStar X)).prod

theorem opWord_def (X : ι → (H →L[ℂ] H)) (w : List (ι × Bool)) :
    opWord X w = (w.map (TauCeti.StarPolynomial.withStar X)).prod := (rfl)

@[simp, grind =]
theorem opWord_nil (X : ι → (H →L[ℂ] H)) : opWord X [] = 1 := (rfl)

@[simp, grind =]
theorem opWord_cons (X : ι → (H →L[ℂ] H)) (a : ι × Bool) (w : List (ι × Bool)) :
    opWord X (a :: w) = TauCeti.StarPolynomial.withStar X a * opWord X w := by
  simp [opWord_def]

@[simp, grind =]
theorem opWord_append (X : ι → (H →L[ℂ] H)) (u v : List (ι × Bool)) :
    opWord X (u ++ v) = opWord X u * opWord X v := by
  simp [opWord_def]

private theorem star_withStar_clm (X : ι → (H →L[ℂ] H)) (a : ι × Bool) :
    star (TauCeti.StarPolynomial.withStar X a) =
      TauCeti.StarPolynomial.withStar X (a.1, !a.2) := by
  rcases a with ⟨i, _ | _⟩ <;> simp [StarPolynomial.withStar_def]

theorem star_opWord (X : ι → (H →L[ℂ] H)) (w : List (ι × Bool)) :
    star (opWord X w) = opWord X (w.reverse.map fun a ↦ (a.1, !a.2)) := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [opWord_cons, star_mul, ih, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, opWord_append, star_withStar_clm]
      rfl

/-- Complex span of words of length `≤ k` in `{X α, (X α)†}`. -/
def opPolySubmodule (X : ι → (H →L[ℂ] H)) (k : ℕ) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ { T | ∃ w : List (ι × Bool), w.length ≤ k ∧ opWord X w = T }

theorem opPolySubmodule_def (X : ι → (H →L[ℂ] H)) (k : ℕ) :
    opPolySubmodule X k =
      Submodule.span ℂ { T | ∃ w : List (ι × Bool), w.length ≤ k ∧ opWord X w = T } := (rfl)

theorem opWord_mem_opPolySubmodule (X : ι → (H →L[ℂ] H)) {w : List (ι × Bool)} {k : ℕ}
    (hw : w.length ≤ k) : opWord X w ∈ opPolySubmodule X k :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem one_mem_opPolySubmodule (X : ι → (H →L[ℂ] H)) (k : ℕ) :
    (1 : H →L[ℂ] H) ∈ opPolySubmodule X k :=
  opWord_nil X ▸ opWord_mem_opPolySubmodule X (Nat.zero_le k)

theorem opPolySubmodule_mono (X : ι → (H →L[ℂ] H)) : Monotone (opPolySubmodule X) :=
  fun _ _ hk ↦ Submodule.span_mono fun _ ⟨w, hw, hT⟩ ↦ ⟨w, hw.trans hk, hT⟩

theorem mul_mem_opPolySubmodule (X : ι → (H →L[ℂ] H)) {k₁ k₂ : ℕ} {A B : H →L[ℂ] H}
    (hA : A ∈ opPolySubmodule X k₁) (hB : B ∈ opPolySubmodule X k₂) :
    A * B ∈ opPolySubmodule X (k₁ + k₂) := by
  refine Submodule.span_induction (fun _ ⟨w₁, hw₁, h1⟩ ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simpa [add_mul] using add_mem hx hy)
    (fun c x _ hx ↦ by simpa [smul_mul_assoc] using Submodule.smul_mem _ c hx) hA
  subst h1
  refine Submodule.span_induction (fun _ ⟨w₂, hw₂, h2⟩ ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simpa [mul_add] using add_mem hx hy)
    (fun c x _ hx ↦ by simpa [mul_smul_comm] using Submodule.smul_mem _ c hx) hB
  subst h2; rw [← opWord_append]
  exact opWord_mem_opPolySubmodule X (by simpa [List.length_append] using Nat.add_le_add hw₁ hw₂)

theorem star_mem_opPolySubmodule (X : ι → (H →L[ℂ] H)) {k : ℕ} {A : H →L[ℂ] H}
    (hA : A ∈ opPolySubmodule X k) : star A ∈ opPolySubmodule X k := by
  refine Submodule.span_induction (fun _ ⟨w, hw, hT⟩ ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simpa [star_add] using add_mem hx hy)
    (fun c x _ hx ↦ by simpa [star_smul] using Submodule.smul_mem _ (star c) hx) hA
  subst hT; rw [star_opWord]
  exact opWord_mem_opPolySubmodule X (by simpa using hw)

theorem adjoint_mem_opPolySubmodule (X : ι → (H →L[ℂ] H)) {k : ℕ} {A : H →L[ℂ] H}
    (hA : A ∈ opPolySubmodule X k) : adjoint A ∈ opPolySubmodule X k :=
  star_mem_opPolySubmodule X hA

/-- Exact bridge between `⋃ k, opPolySubmodule X k` and `StarAlgebra.adjoin ℂ (Set.range X)`. -/
theorem iUnion_opPolySubmodule_eq_starAlgebra_adjoin (X : ι → (H →L[ℂ] H)) :
    (⋃ k : ℕ, (opPolySubmodule X k : Set (H →L[ℂ] H))) =
      (StarAlgebra.adjoin ℂ (Set.range X) : Set (H →L[ℂ] H)) := by
  ext T; constructor
  · have hop_mem : ∀ w : List (ι × Bool), opWord X w ∈ StarAlgebra.adjoin ℂ (Set.range X) := by
      intro w
      induction w with
      | nil => rw [opWord_nil]; exact one_mem _
      | cons a w ih =>
          rw [opWord_cons]; refine mul_mem ?_ ih
          rcases a with ⟨i, _ | _⟩
          · rw [TauCeti.StarPolynomial.withStar_mk_false]
            exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self i)
          · rw [TauCeti.StarPolynomial.withStar_mk_true]
            exact star_mem (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self i))
    rintro ⟨_, ⟨k, rfl⟩, hTk⟩
    refine Submodule.span_induction ?_ (zero_mem _)
      (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun c _ _ hx ↦ SMulMemClass.smul_mem c hx) hTk
    rintro _ ⟨w, _, rfl⟩
    exact hop_mem w
  · intro hT
    rw [← StarPolynomial.range_lift (R := ℂ) X] at hT
    rcases hT with ⟨p, rfl⟩
    have hp : p ∈ (⊤ : Submodule ℂ (StarPolynomial ℂ ι)) := Submodule.mem_top
    rw [← StarPolynomial.span_range_list_prod_withStar (R := ℂ) (ι := ι)] at hp
    refine Submodule.span_induction ?_
      (by rw [map_zero]; exact Set.mem_iUnion.2 ⟨0, zero_mem _⟩) ?_ ?_ hp
    · rintro _ ⟨w, rfl⟩
      refine Set.mem_iUnion.2 ⟨w.length, ?_⟩
      change (StarPolynomial.lift (R := ℂ) X)
        ((w.map (StarPolynomial.withStar (StarPolynomial.X (R := ℂ)))).prod) ∈
          opPolySubmodule X w.length
      have hmap : StarPolynomial.lift (R := ℂ) X
          ((w.map (StarPolynomial.withStar (StarPolynomial.X (R := ℂ)))).prod) = opWord X w := by
        rw [opWord_def, map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun a _ ↦
          StarPolynomial.lift_withStar (R := ℂ) X a)
      rw [hmap]; exact opWord_mem_opPolySubmodule X le_rfl
    · rintro u v _ _ hu hv
      rcases Set.mem_iUnion.1 hu with ⟨k₁, hu₁⟩; rcases Set.mem_iUnion.1 hv with ⟨k₂, hv₂⟩
      refine Set.mem_iUnion.2 ⟨max k₁ k₂, ?_⟩
      rw [map_add]
      exact add_mem (opPolySubmodule_mono X (le_max_left k₁ k₂) hu₁)
        (opPolySubmodule_mono X (le_max_right k₁ k₂) hv₂)
    · rintro c u _ hu
      rcases Set.mem_iUnion.1 hu with ⟨k, huk⟩
      exact Set.mem_iUnion.2 ⟨k, by simpa [map_smul] using Submodule.smul_mem _ c huk⟩

/-- Hermitian polynomial subspace `B_n` of degree `≤ n - 1` in `X_α, X_α†` (Eq. 11). -/
def ladderPolySubspace (X : ι → (H →L[ℂ] H)) (n : ℕ+) : Submodule ℝ (HermitianOp H) :=
  ((opPolySubmodule X ((n : ℕ) - 1)).restrictScalars ℝ).comap HermitianOp.opCLM.toLinearMap

@[simp, grind =]
theorem mem_ladderPolySubspace_iff (X : ι → (H →L[ℂ] H)) (n : ℕ+) (A : HermitianOp H) :
    A ∈ ladderPolySubspace X n ↔ A.op ∈ opPolySubmodule X ((n : ℕ) - 1) := by
  simp [ladderPolySubspace]

omit [CompleteSpace H] in
private theorem real_smul_clm_eq (r : ℝ) (T : H →L[ℂ] H) : r • T = (r : ℂ) • T := by
  rw [← algebraMap_smul ℂ r T, Complex.coe_algebraMap]

theorem mem_ladderPolySubspace_one_iff (X : ι → (H →L[ℂ] H)) (A : HermitianOp H) :
    A ∈ ladderPolySubspace X 1 ↔ ∃ r : ℝ, A = r • 1 := by
  constructor
  · intro hA
    rw [mem_ladderPolySubspace_iff, PNat.one_coe, Nat.sub_self, opPolySubmodule_def] at hA
    have hset : { T : H →L[ℂ] H | ∃ w : List (ι × Bool), w.length ≤ 0 ∧ opWord X w = T } =
        {(1 : H →L[ℂ] H)} := by
      ext T
      simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨w, hw, hT⟩ ↦ by subst hw; exact hT.symm.trans (opWord_nil X),
        fun hT ↦ ⟨[], rfl, hT.symm⟩⟩
    rw [hset, Submodule.mem_span_singleton] at hA; rcases hA with ⟨c, hc⟩
    rcases subsingleton_or_nontrivial H with _ | _
    · exact ⟨0, HermitianOp.ext (by ext x; simp [Subsingleton.elim x 0])⟩
    · have hstar := congrArg star hc
      rw [star_smul, star_one, A.star_op, ← hc] at hstar
      have hdiff : (star c - c) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, sub_eq_zero]; exact hstar
      have hre : (c.re : ℂ) = c :=
        RCLike.conj_eq_iff_re.1 (sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right one_ne_zero))
      refine ⟨c.re, HermitianOp.ext ?_⟩
      rw [HermitianOp.op_smul, HermitianOp.op_one, real_smul_clm_eq, hre, hc]
  · rintro ⟨r, rfl⟩
    rw [mem_ladderPolySubspace_iff, PNat.one_coe, Nat.sub_self, HermitianOp.op_smul,
      HermitianOp.op_one, real_smul_clm_eq]
    exact Submodule.smul_mem _ (r : ℂ) (one_mem_opPolySubmodule X 0)

theorem liouvilleVectorField_eq_zero_of_mem_ladderPolySubspace_one (X : ι → (H →L[ℂ] H))
    {H₁ : HermitianOp H} (hH₁ : H₁ ∈ ladderPolySubspace X 1) :
    liouvilleVectorField H₁ = 0 := by
  rcases (mem_ladderPolySubspace_one_iff X H₁).1 hH₁ with ⟨r, rfl⟩
  ext ρ x
  rw [zero_apply, HermitianTraceClass.toTraceClassEnd_zero,
    OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply,
    toTraceClassEnd_liouvilleVectorField, toContinuousLinearMap_hamiltonianLiouvillianCLM,
    HermitianOp.op_smul, HermitianOp.op_one, real_smul_clm_eq]
  simp

/-- The Lie filtration `(B_{n})_{n ≥ 1}` of star-polynomial Hermitian operators. -/
def ladderLieFiltration (X : ι → (H →L[ℂ] H)) : LieFiltration H where
  subspace := ladderPolySubspace X
  mono _ _ hab _ hA := by
    rw [mem_ladderPolySubspace_iff] at hA ⊢
    exact opPolySubmodule_mono X (Nat.sub_le_sub_right ((PNat.coe_le_coe _ _).2 hab) 1) hA
  lie_mem {a b A B} hA hB := by
    rw [mem_ladderPolySubspace_iff] at hA hB ⊢; rw [HermitianOp.op_lie]
    have ha := a.pos; have hb := b.pos
    have hidx : ((shiftIndex a b : ℕ+) : ℕ) - 1 = ((a : ℕ) - 1) + ((b : ℕ) - 1) := by
      simp only [coe_shiftIndex]; omega
    rw [hidx]
    refine Submodule.smul_mem _ (-Complex.I) (sub_mem (mul_mem_opPolySubmodule X hA hB) ?_)
    rw [Nat.add_comm]; exact mul_mem_opPolySubmodule X hB hA

@[simp, grind =]
theorem ladderLieFiltration_subspace (X : ι → (H →L[ℂ] H)) (n : ℕ+) :
    (ladderLieFiltration X).subspace n = ladderPolySubspace X n := (rfl)

theorem crossLevelLiouville_one_eq_zero (X : ι → (H →L[ℂ] H)) (i : ℕ+)
    (H₁ : (ladderLieFiltration X).subspace 1) :
    crossLevelLiouville (ladderLieFiltration X) i 1 H₁ = 0 := by
  apply LinearMap.ext; intro q
  induction q using Submodule.Quotient.induction_on with
  | _ ρ =>
    rw [← Submodule.mkQ_apply (levelAnnihilator (ladderLieFiltration X) (shiftIndex i 1)) ρ,
      ← levelQuotientMk_def, crossLevelLiouville_mk,
      liouvilleVectorField_eq_zero_of_mem_ladderPolySubspace_one X H₁.2,
      zero_apply, map_zero, LinearMap.zero_apply]

/-- When `StarAlgebra.adjoin ℂ (Set.range X)` is norm-dense in `H →L[ℂ] H`, `ladderPolySubspace X`
forms an `OperatorFiltration H`. -/
def ladderOperatorFiltration (X : ι → (H →L[ℂ] H))
    (hdense : Dense (StarAlgebra.adjoin ℂ (Set.range X) : Set (H →L[ℂ] H))) :
    OperatorFiltration H where
  toLieFiltration := ladderLieFiltration X
  dense_iUnion := by
    rw [Metric.dense_iff]; intro A ε hε
    have hmem : A.op ∈ closure (StarAlgebra.adjoin ℂ (Set.range X) : Set (H →L[ℂ] H)) := by
      rw [hdense.closure_eq]; exact Set.mem_univ _
    rcases Metric.mem_closure_iff.1 hmem ε hε with ⟨P, hP, hdist⟩
    rw [← iUnion_opPolySubmodule_eq_starAlgebra_adjoin X] at hP
    rcases Set.mem_iUnion.1 hP with ⟨k, hPk⟩
    let Q_op : H →L[ℂ] H := (2⁻¹ : ℝ) • (P + star P)
    have hQ_sa : IsSelfAdjoint Q_op := by
      dsimp only [Q_op]
      rw [isSelfAdjoint_iff, real_smul_clm_eq, star_smul, star_add, star_star, Complex.star_def,
        Complex.conj_ofReal, add_comm]
    let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    let Q : HermitianOp H := ⟨Q_op, hQ_sa⟩
    have hQn : Q ∈ (ladderLieFiltration X).subspace n := by
      rw [ladderLieFiltration_subspace, mem_ladderPolySubspace_iff]
      change Q_op ∈ opPolySubmodule X ((k + 1) - 1)
      dsimp only [Q_op]
      rw [Nat.add_sub_cancel, real_smul_clm_eq]
      exact Submodule.smul_mem _ _ (add_mem hPk (star_mem_opPolySubmodule X hPk))
    refine ⟨Q, ?_, Set.mem_iUnion.2 ⟨n, hQn⟩⟩
    rw [Metric.mem_ball, dist_comm, HermitianOp.dist_def, dist_eq_norm]
    have hA_symm : A.op = (2⁻¹ : ℝ) • (A.op + star A.op) := by
      rw [A.star_op, ← two_smul ℝ A.op, smul_smul]; norm_num
    have hdiff : A.op - Q.op = (2⁻¹ : ℝ) • ((A.op - P) + star (A.op - P)) := by
      change A.op - (2⁻¹ : ℝ) • (P + star P) = _
      conv_lhs => rw [hA_symm]
      rw [← smul_sub, star_sub]; congr 1; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖(A.op - P) + star (A.op - P)‖ ≤ 2 * ‖A.op - P‖ :=
      (norm_add_le _ _).trans (by rw [norm_star, two_mul])
    calc (2⁻¹ : ℝ) * ‖(A.op - P) + star (A.op - P)‖
        ≤ (2⁻¹ : ℝ) * (2 * ‖A.op - P‖) := by gcongr
      _ = ‖A.op - P‖ := by ring
      _ < ε := by simpa [dist_eq_norm] using hdist

@[simp, grind =]
theorem ladderOperatorFiltration_toLieFiltration (X : ι → (H →L[ℂ] H))
    (hdense : Dense (StarAlgebra.adjoin ℂ (Set.range X) : Set (H →L[ℂ] H))) :
    (ladderOperatorFiltration X hdense).toLieFiltration = ladderLieFiltration X := (rfl)

/-- Erratum witness: for the nonempty family `X : Unit → (EuclideanSpace ℂ (Fin 2) →L[ℂ] _)`,
`X := fun _ ↦ 1`, `⋃ n, B_n` equals `ℝ ∙ 1` and omits Pauli-`x`, so `ladderPolySubspace X` is not
dense in `HermitianOp`. -/
theorem erratum_ladderPolySubspace_not_always_dense :
    let Q := EuclideanSpace ℂ (Fin 2)
    let X : Unit → (Q →L[ℂ] Q) := fun _ ↦ 1
    (⋃ n : ℕ+, (ladderPolySubspace X n : Set (HermitianOp Q))) =
        (Submodule.span ℝ {(1 : HermitianOp Q)} : Set (HermitianOp Q)) ∧
      ¬ Dense (⋃ n : ℕ+, (ladderPolySubspace X n : Set (HermitianOp Q))) := by
  intro Q X
  have hop_one : ∀ w : List (Unit × Bool), opWord X w = 1 := fun w ↦ by
    induction w with
    | nil => exact opWord_nil X
    | cons a w ih =>
        rw [opWord_cons, ih, mul_one]
        rcases a with ⟨⟨⟩, _ | _⟩ <;> simp [StarPolynomial.withStar_def, X]
  have hunion : (⋃ n : ℕ+, (ladderPolySubspace X n : Set (HermitianOp Q))) =
      (Submodule.span ℝ {(1 : HermitianOp Q)} : Set (HermitianOp Q)) := by
    ext A; simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_span_singleton]; constructor
    · rintro ⟨n, hAn⟩
      have hsub : opPolySubmodule X ((n : ℕ) - 1) = opPolySubmodule X ((1 : ℕ+) - 1) := by
        simp only [opPolySubmodule_def, PNat.one_coe, Nat.sub_self]; congr 1; ext T
        simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨w, _, rfl⟩; exact ⟨[], le_rfl, (hop_one w).symm⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw.trans (Nat.zero_le _), rfl⟩
      rw [mem_ladderPolySubspace_iff, hsub, ← mem_ladderPolySubspace_iff] at hAn
      exact ((mem_ladderPolySubspace_one_iff X A).1 hAn).imp fun _ h ↦ h.symm
    · rintro ⟨r, rfl⟩; exact ⟨1, (mem_ladderPolySubspace_one_iff X (r • 1)).2 ⟨r, rfl⟩⟩
  refine ⟨hunion, fun hdense ↦ ?_⟩
  let e₀ : Q := EuclideanSpace.single 0 1; let e₁ : Q := EuclideanSpace.single 1 1
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := hon.1 0; have he₁ : ‖e₁‖ = 1 := hon.1 1
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := hon.2 (by decide : (1 : Fin 2) ≠ 0)
  let σ_x : HermitianOp Q := ⟨rankOne ℂ e₀ e₁ + rankOne ℂ e₁ e₀, by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_rankOne, adjoint_rankOne,
      add_comm]⟩
  have hxe₀ : σ_x.op e₀ = e₁ := by simp [σ_x, rankOne_apply, h10, he₀]
  have hmem : σ_x ∈ closure (⋃ n : ℕ+, (ladderPolySubspace X n : Set (HermitianOp Q))) := by
    rw [hdense.closure_eq]; exact Set.mem_univ _
  rcases Metric.mem_closure_iff.1 hmem 1 zero_lt_one with ⟨A, hA, hdist⟩
  rw [hunion] at hA; rcases Submodule.mem_span_singleton.1 hA with ⟨r, rfl⟩
  have hnorm_sq : ‖e₁ - (r : ℂ) • e₀‖ ^ 2 = 1 + r ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, h10, mul_zero, map_zero, he₁, norm_smul, he₀,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have h1le : (1 : ℝ) ≤ ‖e₁ - (r : ℂ) • e₀‖ := by
    nlinarith [norm_nonneg (e₁ - (r : ℂ) • e₀), sq_nonneg r, hnorm_sq]
  have hop_apply : (σ_x - r • 1).op e₀ = e₁ - (r : ℂ) • e₀ := by
    rw [HermitianOp.op_sub, sub_apply, hxe₀, HermitianOp.op_smul, HermitianOp.op_one,
      real_smul_clm_eq, smul_apply, one_apply_eq_self]
  have hle_dist : (1 : ℝ) ≤ dist σ_x (r • 1) := by
    calc (1 : ℝ) ≤ ‖e₁ - (r : ℂ) • e₀‖ := h1le
      _ = ‖(σ_x - r • 1).op e₀‖ := by rw [hop_apply]
      _ ≤ ‖(σ_x - r • 1).op‖ * ‖e₀‖ := (σ_x - r • 1).op.le_opNorm e₀
      _ = dist σ_x (r • 1) := by rw [he₀, mul_one, ← HermitianOp.norm_def, dist_eq_norm]
  linarith

end StarPolyFiltration

/-! ### 2. Algebraic Bosonic CCR Normal-Ordering and `IsNormalOrderable` -/

section NormalOrdering

private def normalOrderedListSpan {𝒜 : Type w} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type v}
    (ann cre : ι → 𝒜) (d : ℕ) : Submodule ℂ 𝒜 :=
  Submodule.span ℂ { M | ∃ u v : List ι,
    u.length + v.length ≤ d ∧ (u.map cre).prod * (v.map ann).prod = M }

private theorem ann_listProd_mul_cre_sub_mem {𝒜 : Type w} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type v}
    (ann cre : ι → 𝒜) (c : ι → ι → ℂ)
    (hccr : ∀ i j, ann i * cre j - cre j * ann i = c i j • 1) (v : List ι) (j : ι) :
    (v.map ann).prod * cre j - cre j * (v.map ann).prod ∈
      Submodule.span ℂ { T | ∃ v' : List ι, v'.length ≤ v.length ∧ (v'.map ann).prod = T } := by
  induction v with
  | nil => simp [zero_mem]
  | cons a v ih =>
      have hdecomp : ((a :: v).map ann).prod * cre j - cre j * ((a :: v).map ann).prod =
          ann a * ((v.map ann).prod * cre j - cre j * (v.map ann).prod) +
            (ann a * cre j - cre j * ann a) * (v.map ann).prod := by
        simp only [List.map_cons, List.prod_cons]; noncomm_ring
      rw [hdecomp, hccr a j, smul_mul_assoc, one_mul]
      refine add_mem ?_ (Submodule.smul_mem _ (c a j)
        (Submodule.subset_span ⟨v, Nat.le_succ _, rfl⟩))
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by simpa [mul_add] using add_mem hx hy)
        (fun s x _ hx ↦ by simpa [mul_smul_comm] using Submodule.smul_mem _ s hx) ih
      rintro _ ⟨v', hv', rfl⟩
      exact Submodule.subset_span ⟨a :: v', Nat.succ_le_succ hv', by simp⟩

private theorem normalOrderedListSpan_mul_ann {𝒜 : Type w} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type v}
    (ann cre : ι → 𝒜) {d : ℕ} {M : 𝒜} (hM : M ∈ normalOrderedListSpan ann cre d) (j : ι) :
    M * ann j ∈ normalOrderedListSpan ann cre (d + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simpa [add_mul] using add_mem hx hy)
    (fun c x _ hx ↦ by simpa [smul_mul_assoc] using Submodule.smul_mem _ c hx) hM
  rintro _ ⟨u, v, huv, rfl⟩
  exact Submodule.subset_span ⟨u, v ++ [j], by simp; omega, by simp [mul_assoc]⟩

private theorem normalOrderedListSpan_mul_cre {𝒜 : Type w} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type v}
    (ann cre : ι → 𝒜) (c : ι → ι → ℂ)
    (hccr : ∀ i j, ann i * cre j - cre j * ann i = c i j • 1) {d : ℕ} {M : 𝒜}
    (hM : M ∈ normalOrderedListSpan ann cre d) (j : ι) :
    M * cre j ∈ normalOrderedListSpan ann cre (d + 1) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simpa [add_mul] using add_mem hx hy)
    (fun s x _ hx ↦ by simpa [smul_mul_assoc] using Submodule.smul_mem _ s hx) hM
  rintro _ ⟨u, v, huv, rfl⟩
  have hsplit : ((u.map cre).prod * (v.map ann).prod) * cre j =
      (u.map cre).prod * (cre j * (v.map ann).prod) +
        (u.map cre).prod * ((v.map ann).prod * cre j - cre j * (v.map ann).prod) := by
    noncomm_ring
  rw [hsplit]
  refine add_mem (Submodule.subset_span ⟨u ++ [j], v, by simp; omega, by simp [mul_assoc]⟩) ?_
  have hsub := ann_listProd_mul_cre_sub_mem ann cre c hccr v j
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simpa [mul_add] using add_mem hx hy)
    (fun s x _ hx ↦ by simpa [mul_smul_comm] using Submodule.smul_mem _ s hx) hsub
  rintro _ ⟨v', hv', rfl⟩; exact Submodule.subset_span ⟨u, v', by omega, rfl⟩

/-- **Universal Algebraic Bosonic CCR Normal-Ordering Theorem**: in any associative unital
`ℂ`-algebra `𝒜`, under `[ann i, cre j] = c i j • 1`, every word of length `≤ d` in
`{ann i, cre i}` lies in the span of normal-ordered monomials `(∏ cre)*(∏ ann)` of total
degree `≤ d`. -/
theorem bosonic_ccr_normal_ordering {𝒜 : Type w} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type v}
    (ann cre : ι → 𝒜) (c : ι → ι → ℂ)
    (hccr : ∀ i j, ann i * cre j - cre j * ann i = c i j • 1)
    {d : ℕ} {w : List (ι × Bool)} (hw : w.length ≤ d) :
    (w.map fun x ↦ if x.2 then cre x.1 else ann x.1).prod ∈
      Submodule.span ℂ { M | ∃ (m n : ℕ) (_ : m + n ≤ d) (i' : Fin n → ι) (i : Fin m → ι),
        ((List.ofFn i').map cre).prod * ((List.ofFn i).map ann).prod = M } := by
  have hset : { M : 𝒜 | ∃ u v : List ι, u.length + v.length ≤ d ∧
        (u.map cre).prod * (v.map ann).prod = M } =
      { M | ∃ (m n : ℕ) (_ : m + n ≤ d) (i' : Fin n → ι) (i : Fin m → ι),
        ((List.ofFn i').map cre).prod * ((List.ofFn i).map ann).prod = M } := by
    ext M; constructor
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨v.length, u.length, by omega, fun k ↦ u[k], fun k ↦ v[k], by
        simp [List.ofFn_getElem]⟩
    · rintro ⟨m, n, hmn, i', i, rfl⟩
      exact ⟨List.ofFn i', List.ofFn i, by simp [hmn, Nat.add_comm], rfl⟩
  rw [← hset]; change _ ∈ normalOrderedListSpan ann cre d
  suffices h : ∀ (w : List (ι × Bool)),
      (w.map fun x ↦ if x.2 then cre x.1 else ann x.1).prod ∈
        normalOrderedListSpan ann cre w.length by
    refine Submodule.span_mono (fun _ hM ↦ ?_) (h w)
    rcases hM with ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv.trans hw, rfl⟩
  intro w; induction w using List.reverseRecOn with
  | nil => exact Submodule.subset_span ⟨[], [], by simp, by simp⟩
  | append_singleton w a ih =>
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, List.length_append, List.length_singleton]
      rcases a with ⟨j, _ | _⟩
      · exact normalOrderedListSpan_mul_ann ann cre ih j
      · exact normalOrderedListSpan_mul_cre ann cre c hccr ih j

section BoundedNormalOrdering

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Normal-ordered bounded monomial `a†_{i'_0} ... a†_{i'_{n-1}} a_{i_0} ... a_{i_{m-1}}`. -/
def normalOrderedMonomial (X : ι → (H →L[ℂ] H)) {m n : ℕ} (i' : Fin n → ι) (i : Fin m → ι) :
    H →L[ℂ] H :=
  ((List.ofFn i').map fun α ↦ adjoint (X α)).prod * ((List.ofFn i).map X).prod

theorem normalOrderedMonomial_def (X : ι → (H →L[ℂ] H)) {m n : ℕ} (i' : Fin n → ι)
    (i : Fin m → ι) :
    normalOrderedMonomial X i' i =
      ((List.ofFn i').map fun α ↦ adjoint (X α)).prod * ((List.ofFn i).map X).prod := (rfl)

@[simp]
theorem normalOrderedMonomial_zero_zero (X : ι → (H →L[ℂ] H)) (i' : Fin 0 → ι)
    (i : Fin 0 → ι) : normalOrderedMonomial X i' i = 1 := by
  simp [normalOrderedMonomial_def]

theorem normalOrderedMonomial_eq_opWord (X : ι → (H →L[ℂ] H)) {m n : ℕ} (i' : Fin n → ι)
    (i : Fin m → ι) :
    normalOrderedMonomial X i' i =
      opWord X ((List.ofFn i').map (·, true) ++ (List.ofFn i).map (·, false)) := by
  rw [normalOrderedMonomial_def, opWord_append, opWord_def, opWord_def, List.map_map,
    List.map_map]
  have h1 : (List.ofFn i').map (fun α ↦ adjoint (X α)) =
      (List.ofFn i').map (TauCeti.StarPolynomial.withStar X ∘ fun x ↦ (x, true)) :=
    List.map_congr_left fun α _ ↦ (TauCeti.StarPolynomial.withStar_mk_true X α).symm
  have h2 : (List.ofFn i).map X =
      (List.ofFn i).map (TauCeti.StarPolynomial.withStar X ∘ fun x ↦ (x, false)) :=
    List.map_congr_left fun α _ ↦ (TauCeti.StarPolynomial.withStar_mk_false X α).symm
  rw [h1, h2]

/-- Complex span of normal-ordered monomials of total order `m + n ≤ d`. -/
def normalOrderedSubmodule (X : ι → (H →L[ℂ] H)) (d : ℕ) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ { M | ∃ (m n : ℕ) (_ : m + n ≤ d) (i' : Fin n → ι) (i : Fin m → ι),
    normalOrderedMonomial X i' i = M }

theorem normalOrderedSubmodule_def (X : ι → (H →L[ℂ] H)) (d : ℕ) :
    normalOrderedSubmodule X d = Submodule.span ℂ
      { M | ∃ (m n : ℕ) (_ : m + n ≤ d) (i' : Fin n → ι) (i : Fin m → ι),
        normalOrderedMonomial X i' i = M } := (rfl)

theorem normalOrderedSubmodule_le_opPolySubmodule (X : ι → (H →L[ℂ] H)) (d : ℕ) :
    normalOrderedSubmodule X d ≤ opPolySubmodule X d := by
  refine Submodule.span_le.2 ?_
  rintro M ⟨m, n, hmn, i', i, rfl⟩
  rw [normalOrderedMonomial_eq_opWord]
  exact opWord_mem_opPolySubmodule X (by simp; omega)

/-- Bounded normal-orderability `opPolySubmodule X d ≤ normalOrderedSubmodule X d` for all `d`. -/
def IsNormalOrderable (X : ι → (H →L[ℂ] H)) : Prop :=
  ∀ d : ℕ, opPolySubmodule X d ≤ normalOrderedSubmodule X d

theorem isNormalOrderable_iff (X : ι → (H →L[ℂ] H)) :
    IsNormalOrderable X ↔ ∀ d : ℕ, opPolySubmodule X d ≤ normalOrderedSubmodule X d := Iff.rfl

theorem opPolySubmodule_eq_normalOrderedSubmodule_of_isNormalOrderable (X : ι → (H →L[ℂ] H))
    (hNO : IsNormalOrderable X) (d : ℕ) :
    opPolySubmodule X d = normalOrderedSubmodule X d :=
  le_antisymm (hNO d) (normalOrderedSubmodule_le_opPolySubmodule X d)

theorem isNormalOrderable_of_ccr (X : ι → (H →L[ℂ] H)) (c : ι → ι → ℂ)
    (hccr : ∀ i j, X i * adjoint (X j) - adjoint (X j) * X i = c i j • 1) :
    IsNormalOrderable X := by
  intro d; refine Submodule.span_le.2 ?_; rintro T ⟨w, hw, rfl⟩
  have hw_eq : w.map (TauCeti.StarPolynomial.withStar X) =
      w.map (fun x ↦ if x.2 then adjoint (X x.1) else X x.1) :=
    List.map_congr_left fun x _ ↦ TauCeti.StarPolynomial.withStar_def X x
  rw [opWord_def, hw_eq]
  exact bosonic_ccr_normal_ordering X (fun i ↦ adjoint (X i)) c hccr hw

private abbrev QubitSpace := EuclideanSpace ℂ (Fin 2)
private def qE0 : QubitSpace := EuclideanSpace.single 0 1
private def qE1 : QubitSpace := EuclideanSpace.single 1 1

private theorem qE0_norm : ‖qE0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
private theorem qE1_norm : ‖qE1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
private theorem qInner_01 : ⟪qE0, qE1⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)
private theorem qInner_10 : ⟪qE1, qE0⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide)
private theorem qInner_00 : ⟪qE0, qE0⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, qE0_norm]; norm_num
private theorem qInner_11 : ⟪qE1, qE1⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, qE1_norm]; norm_num

private theorem qSpan (x : QubitSpace) : x = ⟪qE0, x⟫_ℂ • qE0 + ⟪qE1, x⟫_ℂ • qE1 := by
  ext j
  fin_cases j <;>
    simp [qE0, qE1, EuclideanSpace.inner_single_left, EuclideanSpace.single]

private theorem qEnd_decomp (T : QubitSpace →L[ℂ] QubitSpace) :
    T = ⟪qE0, T qE0⟫_ℂ • rankOne ℂ qE0 qE0 + ⟪qE1, T qE0⟫_ℂ • rankOne ℂ qE1 qE0 +
      ⟪qE0, T qE1⟫_ℂ • rankOne ℂ qE0 qE1 + ⟪qE1, T qE1⟫_ℂ • rankOne ℂ qE1 qE1 := by
  apply ContinuousLinearMap.ext; intro x
  conv_lhs => rw [qSpan x, map_add, map_smul, map_smul, qSpan (T qE0), qSpan (T qE1)]
  simp only [add_apply, smul_apply, rankOne_apply]
  module

private def qubitStepX : Unit → (QubitSpace →L[ℂ] QubitSpace) := fun _ ↦ rankOne ℂ qE0 qE1

private theorem qubitStepX_normalOrderable_two : normalOrderedSubmodule qubitStepX 2 = ⊤ := by
  rw [eq_top_iff]; rintro T -
  have h10 : adjoint (qubitStepX ()) = rankOne ℂ qE1 qE0 := adjoint_rankOne qE0 qE1
  have h11 : adjoint (qubitStepX ()) * qubitStepX () = rankOne ℂ qE1 qE1 := by
    apply ContinuousLinearMap.ext; intro x
    rw [mul_apply_eq_comp]
    simp [qubitStepX, rankOne_apply, qE0_norm]
  have hid : rankOne ℂ qE0 qE0 + rankOne ℂ qE1 qE1 = (1 : QubitSpace →L[ℂ] QubitSpace) := by
    apply ContinuousLinearMap.ext; intro x
    simpa [rankOne_apply] using (qSpan x).symm
  have h00 : rankOne ℂ qE0 qE0 = 1 - adjoint (qubitStepX ()) * qubitStepX () := by
    rw [← hid, h11, add_sub_cancel_right]
  rw [qEnd_decomp T, h00, ← h10, ← h11]
  have m1 : (1 : QubitSpace →L[ℂ] QubitSpace) ∈ normalOrderedSubmodule qubitStepX 2 :=
    Submodule.subset_span ⟨0, 0, by decide, Fin.elim0, Fin.elim0, by simp⟩
  have mX : qubitStepX () ∈ normalOrderedSubmodule qubitStepX 2 :=
    Submodule.subset_span ⟨1, 0, by decide, Fin.elim0, fun _ ↦ (), by
      simp [normalOrderedMonomial]⟩
  have mXa : adjoint (qubitStepX ()) ∈ normalOrderedSubmodule qubitStepX 2 :=
    Submodule.subset_span ⟨0, 1, by decide, fun _ ↦ (), Fin.elim0, by
      simp [normalOrderedMonomial]⟩
  have mXX : adjoint (qubitStepX ()) * qubitStepX () ∈ normalOrderedSubmodule qubitStepX 2 :=
    Submodule.subset_span ⟨1, 1, by decide, fun _ ↦ (), fun _ ↦ (), by
      simp [normalOrderedMonomial]⟩
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (sub_mem m1 mXX))
    (Submodule.smul_mem _ _ mXa)) (Submodule.smul_mem _ _ mX)) (Submodule.smul_mem _ _ mXX)

private theorem isNormalOrderable_qubitStepX : IsNormalOrderable qubitStepX := by
  intro d; rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · intro T hT
      rcases Submodule.mem_span_singleton.1 (by simpa [opPolySubmodule_def] using hT) with
        ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span
        ⟨0, 0, by decide, Fin.elim0, Fin.elim0, by simp⟩)
    · refine Submodule.span_le.2 ?_; rintro T ⟨w, hw, rfl⟩
      rcases w with _ | ⟨⟨⟨⟩, _ | _⟩, w'⟩
      · exact Submodule.subset_span ⟨0, 0, by decide, Fin.elim0, Fin.elim0, by simp⟩
      · have hw' : w' = [] :=
          List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ hw))
        subst hw'
        have hm : qubitStepX () ∈ normalOrderedSubmodule qubitStepX 1 :=
          Submodule.subset_span ⟨1, 0, by decide, Fin.elim0, fun _ ↦ (), by
            simp [normalOrderedMonomial]⟩
        simpa [opWord_cons] using hm
      · have hw' : w' = [] :=
          List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ hw))
        subst hw'
        have hm : adjoint (qubitStepX ()) ∈ normalOrderedSubmodule qubitStepX 1 :=
          Submodule.subset_span ⟨0, 1, by decide, fun _ ↦ (), Fin.elim0, by
            simp [normalOrderedMonomial]⟩
        simpa [opWord_cons, ContinuousLinearMap.star_eq_adjoint] using hm
  · have hsub : normalOrderedSubmodule qubitStepX 2 ≤ normalOrderedSubmodule qubitStepX d :=
      Submodule.span_mono fun _ ⟨m, n, hmn, i', i, hM⟩ ↦ ⟨m, n, hmn.trans hd, i', i, hM⟩
    rw [qubitStepX_normalOrderable_two] at hsub; exact le_top.trans hsub

/-- Joint non-degenerate qubit witness on `EuclideanSpace ℂ (Fin 2)` with `X () = |0⟩⟨1|`,
satisfying BOTH density of `StarAlgebra.adjoin ℂ (Set.range X)` and `IsNormalOrderable X`. -/
theorem exists_qubit_canonicalHierarchy_witness :
    let Q := EuclideanSpace ℂ (Fin 2)
    ∃ (X : Unit → (Q →L[ℂ] Q)),
      Dense (StarAlgebra.adjoin ℂ (Set.range X) : Set (Q →L[ℂ] Q)) ∧
      opPolySubmodule X 2 = ⊤ ∧
      normalOrderedSubmodule X 2 = ⊤ ∧
      IsNormalOrderable X := by
  have hop2 : opPolySubmodule qubitStepX 2 = ⊤ :=
    eq_top_iff.2 (qubitStepX_normalOrderable_two.symm ▸
      normalOrderedSubmodule_le_opPolySubmodule qubitStepX 2)
  have hdense : Dense (StarAlgebra.adjoin ℂ (Set.range qubitStepX) :
      Set (QubitSpace →L[ℂ] QubitSpace)) := by
    have huniv : (StarAlgebra.adjoin ℂ (Set.range qubitStepX) :
        Set (QubitSpace →L[ℂ] QubitSpace)) = Set.univ := by
      rw [← iUnion_opPolySubmodule_eq_starAlgebra_adjoin qubitStepX]
      exact Set.eq_univ_iff_forall.2 fun _ ↦ Set.mem_iUnion.2 ⟨2, hop2.symm ▸ Submodule.mem_top⟩
    rw [huniv]; exact dense_univ
  exact ⟨qubitStepX, hdense, hop2, qubitStepX_normalOrderable_two, isNormalOrderable_qubitStepX⟩

end BoundedNormalOrdering

end NormalOrdering

/-! ### 3. Reduced Density Matrices `Γ^{(m,n)}`, Encoding `ε_k`, and Eqs. (13) & (16) -/

/-- Finite-order collection `Γ_k = (Γ^{(m,n)} : m + n < k)` of reduced density matrices. -/
@[expose]
def RDMLevelData (ι : Type v) (k : ℕ+) : Type v :=
  ∀ (m n : ℕ), m + n < (k : ℕ) → (Fin n → ι) → (Fin m → ι) → ℂ

namespace RDMLevelData

/-- Zero element of `RDMLevelData ι k`. -/
instance instZero (ι : Type v) (k : ℕ+) : Zero (RDMLevelData ι k) := ⟨fun _ _ _ _ _ ↦ 0⟩
/-- Addition on `RDMLevelData ι k`. -/
instance instAdd (ι : Type v) (k : ℕ+) : Add (RDMLevelData ι k) :=
  ⟨fun f g m n h i' i ↦ f m n h i' i + g m n h i' i⟩
/-- Negation on `RDMLevelData ι k`. -/
instance instNeg (ι : Type v) (k : ℕ+) : Neg (RDMLevelData ι k) :=
  ⟨fun f m n h i' i ↦ -f m n h i' i⟩
/-- Subtraction on `RDMLevelData ι k`. -/
instance instSub (ι : Type v) (k : ℕ+) : Sub (RDMLevelData ι k) :=
  ⟨fun f g m n h i' i ↦ f m n h i' i - g m n h i' i⟩
/-- Natural-number scalar multiplication on `RDMLevelData ι k`. -/
instance instSMulNat (ι : Type v) (k : ℕ+) : SMul ℕ (RDMLevelData ι k) :=
  ⟨fun c f m n h i' i ↦ c • f m n h i' i⟩
/-- Integer scalar multiplication on `RDMLevelData ι k`. -/
instance instSMulInt (ι : Type v) (k : ℕ+) : SMul ℤ (RDMLevelData ι k) :=
  ⟨fun c f m n h i' i ↦ c • f m n h i' i⟩
/-- Real scalar multiplication on `RDMLevelData ι k`. -/
instance instSMulReal (ι : Type v) (k : ℕ+) : SMul ℝ (RDMLevelData ι k) :=
  ⟨fun r f m n h i' i ↦ r • f m n h i' i⟩

@[simp, grind =] theorem zero_apply {ι : Type v} {k : ℕ+} (m n : ℕ) (h : m + n < (k : ℕ))
    (i' : Fin n → ι) (i : Fin m → ι) : (0 : RDMLevelData ι k) m n h i' i = 0 := (rfl)
@[simp, grind =] theorem add_apply {ι : Type v} {k : ℕ+} (f g : RDMLevelData ι k) (m n : ℕ)
    (h : m + n < (k : ℕ)) (i' : Fin n → ι) (i : Fin m → ι) :
    (f + g) m n h i' i = f m n h i' i + g m n h i' i := (rfl)
@[simp, grind =] theorem smul_apply {ι : Type v} {k : ℕ+} (r : ℝ) (f : RDMLevelData ι k)
    (m n : ℕ) (h : m + n < (k : ℕ)) (i' : Fin n → ι) (i : Fin m → ι) :
    (r • f) m n h i' i = r • f m n h i' i := (rfl)

/-- Additive commutative group structure on `RDMLevelData ι k`. -/
instance instAddCommGroup (ι : Type v) (k : ℕ+) : AddCommGroup (RDMLevelData ι k) where
  add_assoc _ _ _ := by funext m n h i' i; exact add_assoc _ _ _
  zero_add _ := by funext m n h i' i; exact zero_add _
  add_zero _ := by funext m n h i' i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by funext m n h i' i; exact zero_nsmul _
  nsmul_succ _ _ := by funext m n h i' i; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by funext m n h i' i; exact zero_zsmul _
  zsmul_succ' _ _ := by funext m n h i' i; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by funext m n h i' i; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by funext m n h i' i; exact neg_add_cancel _
  add_comm _ _ := by funext m n h i' i; exact add_comm _ _
  sub_eq_add_neg _ _ := by funext m n h i' i; exact sub_eq_add_neg _ _

/-- Real vector space structure on `RDMLevelData ι k`. -/
instance instModuleReal (ι : Type v) (k : ℕ+) : Module ℝ (RDMLevelData ι k) where
  one_smul _ := by funext m n h i' i; simp only [smul_apply, one_smul]
  mul_smul _ _ _ := by funext m n h i' i; simp only [smul_apply, mul_smul]
  smul_zero _ := by funext m n h i' i; simp only [smul_apply, zero_apply, smul_zero]
  smul_add _ _ _ := by funext m n h i' i; simp only [smul_apply, add_apply, smul_add]
  add_smul _ _ _ := by funext m n h i' i; simp only [smul_apply, add_apply, add_smul]
  zero_smul _ := by funext m n h i' i; simp only [smul_apply, zero_apply, zero_smul]

end RDMLevelData

section RDMHierarchy

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Reduced density matrix
`Γ^{(m,n)}_{(i', i)}[ρ] = Tr(ρ a†_{i'_0}...a†_{i'_{n-1}} a_{i_0}...a_{i_{m-1}})` (Eq. 12). -/
def reducedDensityMatrix (X : ι → (H →L[ℂ] H)) (ρ : HermitianTraceClass H) {m n : ℕ}
    (i' : Fin n → ι) (i : Fin m → ι) : ℂ :=
  traceClassTraceCLM ℂ H (mulRightCLM (normalOrderedMonomial X i' i) ρ.toTraceClassEnd)

theorem reducedDensityMatrix_def (X : ι → (H →L[ℂ] H)) (ρ : HermitianTraceClass H) {m n : ℕ}
    (i' : Fin n → ι) (i : Fin m → ι) :
    reducedDensityMatrix X ρ i' i =
      traceClassTraceCLM ℂ H (mulRightCLM (normalOrderedMonomial X i' i) ρ.toTraceClassEnd) :=
  (rfl)

theorem reducedDensityMatrix_eq_mulLeft (X : ι → (H →L[ℂ] H)) (ρ : HermitianTraceClass H)
    {m n : ℕ} (i' : Fin n → ι) (i : Fin m → ι) :
    reducedDensityMatrix X ρ i' i =
      traceClassTraceCLM ℂ H (mulLeftCLM (normalOrderedMonomial X i' i) ρ.toTraceClassEnd) :=
  (traceClassTraceCLM_mulLeft_eq_mulRight (normalOrderedMonomial X i' i) ρ.toTraceClassEnd).symm

/-- `reducedDensityMatrix X · i' i` bundled as a continuous `ℝ`-linear functional. -/
def reducedDensityMatrixCLM (X : ι → (H →L[ℂ] H)) {m n : ℕ} (i' : Fin n → ι)
    (i : Fin m → ι) : HermitianTraceClass H →L[ℝ] ℂ :=
  ((traceClassTraceCLM ℂ H).restrictScalars ℝ).comp
    (((mulRightCLM (normalOrderedMonomial X i' i)).restrictScalars ℝ).comp
      HermitianTraceClass.toTraceClassEndCLM)

@[simp, grind =]
theorem reducedDensityMatrixCLM_apply (X : ι → (H →L[ℂ] H)) {m n : ℕ} (i' : Fin n → ι)
    (i : Fin m → ι) (ρ : HermitianTraceClass H) :
    reducedDensityMatrixCLM X i' i ρ = reducedDensityMatrix X ρ i' i := by
  simp [reducedDensityMatrixCLM, reducedDensityMatrix]

/-- Real Hermitian part `1/2 (M + M†)` of `M : H →L[ℂ] H`. -/
def reHermitianOp (M : H →L[ℂ] H) : HermitianOp H where
  op := (2⁻¹ : ℝ) • (M + star M)
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, ← algebraMap_smul ℂ (2⁻¹ : ℝ), Complex.coe_algebraMap, star_smul,
      star_add, star_star, Complex.star_def, Complex.conj_ofReal, add_comm]

/-- Imaginary Hermitian part `(-i/2)(M - M†)` of `M : H →L[ℂ] H`. -/
def imHermitianOp (M : H →L[ℂ] H) : HermitianOp H where
  op := (-Complex.I / 2) • (M - star M)
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, star_div₀, star_neg, Complex.star_def,
      Complex.conj_I, map_ofNat, neg_neg, ← neg_sub, smul_neg, ← neg_smul, neg_div]

theorem reHermitianOp_add_I_smul_imHermitianOp (M : H →L[ℂ] H) :
    (reHermitianOp M).op + Complex.I • (imHermitianOp M).op = M := by
  change (2⁻¹ : ℝ) • (M + star M) + Complex.I • ((-Complex.I / 2) • (M - star M)) = M
  rw [← algebraMap_smul ℂ (2⁻¹ : ℝ), Complex.coe_algebraMap, smul_smul]
  have hc : Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) := by
    linear_combination -(Complex.I_sq / 2)
  rw [hc, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ext x; simp only [add_apply, smul_apply, sub_apply]; module

theorem reHermitianOp_mem_ladderPolySubspace (X : ι → (H →L[ℂ] H)) {k : ℕ+} {M : H →L[ℂ] H}
    (hM : M ∈ opPolySubmodule X ((k : ℕ) - 1)) :
    reHermitianOp M ∈ ladderPolySubspace X k := by
  rw [mem_ladderPolySubspace_iff]
  change (2⁻¹ : ℝ) • (M + star M) ∈ opPolySubmodule X ((k : ℕ) - 1)
  rw [← algebraMap_smul ℂ (2⁻¹ : ℝ), Complex.coe_algebraMap]
  exact Submodule.smul_mem _ _ (add_mem hM (star_mem_opPolySubmodule X hM))

theorem imHermitianOp_mem_ladderPolySubspace (X : ι → (H →L[ℂ] H)) {k : ℕ+} {M : H →L[ℂ] H}
    (hM : M ∈ opPolySubmodule X ((k : ℕ) - 1)) :
    imHermitianOp M ∈ ladderPolySubspace X k := by
  rw [mem_ladderPolySubspace_iff]
  change (-Complex.I / 2) • (M - star M) ∈ opPolySubmodule X ((k : ℕ) - 1)
  exact Submodule.smul_mem _ _ (sub_mem hM (star_mem_opPolySubmodule X hM))

private def traceMulRightLM (ρ : HermitianTraceClass H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun M := traceClassTraceCLM ℂ H (mulRightCLM M ρ.toTraceClassEnd)
  map_add' A B := by
    have hadd : mulRightCLM (A + B) ρ.toTraceClassEnd =
        mulRightCLM A ρ.toTraceClassEnd + mulRightCLM B ρ.toTraceClassEnd := by
      apply OperatorGauge.Carrier.ext
      simp [toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.comp_add]
    rw [hadd, map_add]
  map_smul' c A := by
    have hsmul : mulRightCLM (c • A) ρ.toTraceClassEnd = c • mulRightCLM A ρ.toTraceClassEnd := by
      apply OperatorGauge.Carrier.ext
      simp [toContinuousLinearMap_mulRightCLM]
    rw [hsmul, map_smul, RingHom.id_apply]

private theorem traceMulRightLM_eq_tracePairing (ρ : HermitianTraceClass H) (M : H →L[ℂ] H) :
    traceMulRightLM ρ M =
      (tracePairing ρ (reHermitianOp M) : ℂ) +
        Complex.I * (tracePairing ρ (imHermitianOp M) : ℂ) := by
  conv_lhs => rw [← reHermitianOp_add_I_smul_imHermitianOp M]
  rw [map_add, map_smul, smul_eq_mul]
  simp only [traceMulRightLM, LinearMap.coe_mk, AddHom.coe_mk, ← ofReal_tracePairing_eq_mulRight]

private def rawRDMEncodingLM (X : ι → (H →L[ℂ] H)) (k : ℕ+) :
    HermitianTraceClass H →ₗ[ℝ] RDMLevelData ι k where
  toFun ρ m n _ i' i := reducedDensityMatrix X ρ i' i
  map_add' ρ σ := by
    funext m n hmn i' i
    rw [← reducedDensityMatrixCLM_apply, map_add, reducedDensityMatrixCLM_apply,
      reducedDensityMatrixCLM_apply]
    rfl
  map_smul' r ρ := by
    funext m n hmn i' i
    rw [← reducedDensityMatrixCLM_apply, map_smul, reducedDensityMatrixCLM_apply]
    rfl

/-- Linear encoding `ε_k : [ρ]_k ↦ Γ_k[ρ]` (line 159). -/
def rdmEncoding (X : ι → (H →L[ℂ] H)) (k : ℕ+) :
    LevelQuotient (ladderLieFiltration X) k →ₗ[ℝ] RDMLevelData ι k :=
  (levelAnnihilator (ladderLieFiltration X) k).liftQ (rawRDMEncodingLM X k) fun ρ hρ ↦ by
    rw [LinearMap.mem_ker]; funext m n hmn i' i; change reducedDensityMatrix X ρ i' i = 0
    have hM : normalOrderedMonomial X i' i ∈ opPolySubmodule X ((k : ℕ) - 1) :=
      normalOrderedSubmodule_le_opPolySubmodule X ((k : ℕ) - 1)
        (Submodule.subset_span ⟨m, n, by omega, i', i, rfl⟩)
    have hre := mem_levelAnnihilator_iff.1 hρ _ (reHermitianOp_mem_ladderPolySubspace X hM)
    have him := mem_levelAnnihilator_iff.1 hρ _ (imHermitianOp_mem_ladderPolySubspace X hM)
    rw [reducedDensityMatrix_def]
    change traceMulRightLM ρ (normalOrderedMonomial X i' i) = 0
    rw [traceMulRightLM_eq_tracePairing, hre, him]; simp

@[simp, grind =]
theorem rdmEncoding_mk (X : ι → (H →L[ℂ] H)) (k : ℕ+) (ρ : HermitianTraceClass H)
    (m n : ℕ) (hmn : m + n < (k : ℕ)) (i' : Fin n → ι) (i : Fin m → ι) :
    rdmEncoding X k (levelQuotientMk (ladderLieFiltration X) k ρ) m n hmn i' i =
      reducedDensityMatrix X ρ i' i := by
  rw [rdmEncoding]
  simp [levelQuotientMk_def, rawRDMEncodingLM]
  rfl

/-- Under `IsNormalOrderable X`, `ε_k : [ρ]_k ↦ Γ_k[ρ]` is injective (line 159). -/
theorem rdmEncoding_injective (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (k : ℕ+) :
    Function.Injective (rdmEncoding X k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ ρ =>
    rw [← Submodule.mkQ_apply (levelAnnihilator (ladderLieFiltration X) k) ρ,
      ← levelQuotientMk_def] at hq ⊢
    rw [LinearMap.mem_ker] at hq
    rw [levelQuotientMk_eq_zero_iff, mem_levelAnnihilator_iff]
    intro A hA; rw [ladderLieFiltration_subspace, mem_ladderPolySubspace_iff] at hA
    have htr0 : traceMulRightLM ρ A.op = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) (hNO ((k : ℕ) - 1) hA)
      rintro _ ⟨m, n, hmn, i', i, rfl⟩
      have hk := k.pos
      have hq' :=
        congrFun (congrFun (congrFun (congrFun (congrFun hq m) n) (by omega)) i') i
      rwa [rdmEncoding_mk] at hq'
    change traceClassTraceCLM ℂ H (mulRightCLM A.op ρ.toTraceClassEnd) = 0 at htr0
    rwa [← ofReal_tracePairing_eq_mulRight, Complex.ofReal_eq_zero] at htr0

/-- Linear equivalence `ε_k : [ρ]_k ≃ₗ[ℝ] LinearMap.range (rdmEncoding X k)` (line 159). -/
def rdmEncodingEquivRange (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (k : ℕ+) :
    LevelQuotient (ladderLieFiltration X) k ≃ₗ[ℝ] LinearMap.range (rdmEncoding X k) :=
  LinearEquiv.ofInjective (rdmEncoding X k) (rdmEncoding_injective X hNO k)

@[simp, grind =]
theorem rdmEncodingEquivRange_apply (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (k : ℕ+)
    (q : LevelQuotient (ladderLieFiltration X) k) :
    ((rdmEncodingEquivRange X hNO k q : LinearMap.range (rdmEncoding X k)) : RDMLevelData ι k) =
      rdmEncoding X k q := (rfl)

@[simp, grind =]
theorem rdmEncodingEquivRange_symm_mk (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (k : ℕ+)
    (ρ : HermitianTraceClass H) :
    (rdmEncodingEquivRange X hNO k).symm ⟨rdmEncoding X k
      (levelQuotientMk (ladderLieFiltration X) k ρ), LinearMap.mem_range_self _ _⟩ =
      levelQuotientMk (ladderLieFiltration X) k ρ :=
  (rdmEncodingEquivRange X hNO k).symm_apply_apply _

/-- Hierarchy RDM cross-level term `ε_i [ε_{i+r-1}⁻¹(Γ_{i+r-1}), H_r]` (Eqs. 13 and 16). -/
def rdmCrossLevelTerm (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (i r : ℕ+)
    (H_r : (ladderLieFiltration X).subspace r)
    (Γ_ir : LinearMap.range (rdmEncoding X (shiftIndex i r))) : RDMLevelData ι i :=
  rdmEncoding X i (crossLevelLiouville (ladderLieFiltration X) i r H_r
    ((rdmEncodingEquivRange X hNO (shiftIndex i r)).symm Γ_ir))

/-- **Eq. (16) (line 190)**: `i ε_i [ε_j⁻¹(Γ^{(m,n)}), A] = -i Tr(ρ [a†...a, A])`. -/
theorem rdmCrossLevelTerm_eq_neg_I_trace_commutator (X : ι → (H →L[ℂ] H))
    (hNO : IsNormalOrderable X) (i r : ℕ+) (H_r : (ladderLieFiltration X).subspace r)
    (ρ : HermitianTraceClass H) (Γ_ir : LinearMap.range (rdmEncoding X (shiftIndex i r)))
    (hΓ : Γ_ir.1 = rdmEncoding X (shiftIndex i r)
      (levelQuotientMk (ladderLieFiltration X) (shiftIndex i r) ρ))
    (m n : ℕ) (hmn : m + n < (i : ℕ)) (i' : Fin n → ι) (idx : Fin m → ι) :
    rdmCrossLevelTerm X hNO i r H_r Γ_ir m n hmn i' idx =
      (-Complex.I) * traceClassTraceCLM ℂ H (mulRightCLM
        (normalOrderedMonomial X i' idx * H_r.1.op - H_r.1.op * normalOrderedMonomial X i' idx)
        ρ.toTraceClassEnd) := by
  have hΓ_eq : Γ_ir = ⟨rdmEncoding X (shiftIndex i r)
      (levelQuotientMk (ladderLieFiltration X) (shiftIndex i r) ρ),
      LinearMap.mem_range_self _ _⟩ := Subtype.ext hΓ
  rw [rdmCrossLevelTerm, hΓ_eq, rdmEncodingEquivRange_symm_mk, crossLevelLiouville_mk,
    rdmEncoding_mk, reducedDensityMatrix_def]
  let M := normalOrderedMonomial X i' idx
  have h1 : mulRightCLM M (liouvilleVectorField H_r.1 ρ).toTraceClassEnd =
      Complex.I • (mulRightCLM (H_r.1.op * M) ρ.toTraceClassEnd -
        sandwichCLM H_r.1.op M ρ.toTraceClassEnd) := by
    apply OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_mulRightCLM, toTraceClassEnd_liouvilleVectorField_eq_commutator,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_sub,
      toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_mulRightCLM, toContinuousLinearMap_sandwichCLM]
    ext x; simp [ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  have hMsub : mulRightCLM (M * H_r.1.op - H_r.1.op * M) ρ.toTraceClassEnd =
      mulRightCLM (M * H_r.1.op) ρ.toTraceClassEnd -
        mulRightCLM (H_r.1.op * M) ρ.toTraceClassEnd := by
    apply OperatorGauge.Carrier.ext
    simp [toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.comp_sub]
  rw [h1, map_smul, map_sub, traceClassTraceCLM_sandwichCLM,
    traceClassTraceCLM_mulLeft_eq_mulRight, hMsub, map_sub, smul_eq_mul]
  change Complex.I * (traceClassTraceCLM ℂ H (mulRightCLM (H_r.1.op * M) ρ.toTraceClassEnd) -
      traceClassTraceCLM ℂ H (mulRightCLM (M * H_r.1.op) ρ.toTraceClassEnd)) = _
  ring

private theorem liouvilleVectorField_add (A B : HermitianOp H) (ρ : HermitianTraceClass H) :
    liouvilleVectorField (A + B) ρ = liouvilleVectorField A ρ + liouvilleVectorField B ρ := by
  apply HermitianTraceClass.ext; apply OperatorGauge.Carrier.ext; ext x
  simp [toTraceClassEnd_liouvilleVectorField, toContinuousLinearMap_hamiltonianLiouvillianCLM]
  module

/-- **Eq. (13) (line 161)**: for `H_tot = H₂ + H₃ + H₄ + H₅` (`H_r ∈ B_r`) and `ρ' = i [ρ, H_tot]`,
`∂_t Γ_i = ∑_{r=2}^5 i ε_i [ε_{i+r-1}⁻¹(Γ_{i+r-1}), H_r]`. -/
theorem canonical_b5_rdm_hierarchy_evolution (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    {H_tot : HermitianOp H} (hH : H_tot = H₂.1 + H₃.1 + H₄.1 + H₅.1)
    {ρ : ℝ → HermitianTraceClass H} {t : ℝ}
    (hρ : HasDerivAt ρ (liouvilleVectorField H_tot (ρ t)) t)
    (i : ℕ+) (m n : ℕ) (hmn : m + n < (i : ℕ)) (i' : Fin n → ι) (idx : Fin m → ι) :
    let Γ := fun (r : ℕ+) ↦
      (⟨rdmEncoding X (shiftIndex i r)
        (levelQuotientMk (ladderLieFiltration X) (shiftIndex i r) (ρ t)),
        LinearMap.mem_range_self _ _⟩ : LinearMap.range (rdmEncoding X (shiftIndex i r)))
    HasDerivAt
      (fun s ↦ rdmEncoding X i (levelQuotientMk (ladderLieFiltration X) i (ρ s)) m n hmn i' idx)
      ((rdmCrossLevelTerm X hNO i 2 H₂ (Γ 2) + rdmCrossLevelTerm X hNO i 3 H₃ (Γ 3) +
        rdmCrossLevelTerm X hNO i 4 H₄ (Γ 4) + rdmCrossLevelTerm X hNO i 5 H₅ (Γ 5))
          m n hmn i' idx) t := by
  intro Γ
  have hderiv := (reducedDensityMatrixCLM X i' idx).hasFDerivAt.comp_hasDerivAt t hρ
  have hfun : (reducedDensityMatrixCLM X i' idx ∘ ρ) = fun s ↦
      rdmEncoding X i (levelQuotientMk (ladderLieFiltration X) i (ρ s)) m n hmn i' idx := by
    funext s; simp
  rw [hfun] at hderiv
  refine hderiv.congr_deriv ?_
  have hterm : ∀ (r : ℕ+) (H_r : (ladderLieFiltration X).subspace r),
      rdmCrossLevelTerm X hNO i r H_r (Γ r) m n hmn i' idx =
        reducedDensityMatrix X (liouvilleVectorField H_r.1 (ρ t)) i' idx := fun r H_r ↦ by
    rw [rdmCrossLevelTerm, rdmEncodingEquivRange_symm_mk, crossLevelLiouville_mk, rdmEncoding_mk]
  simp only [RDMLevelData.add_apply, hterm, hH, liouvilleVectorField_add,
    ← reducedDensityMatrixCLM_apply, map_add]

end RDMHierarchy

/-! ### 4. Zero-Truncation, Mean-Field Cluster Expansion, and Observable Factorization -/

section TruncationClusterAndObservables

variable {ι : Type v} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Single cross-level term in the finite-`N` zero-truncation of Eq. (13). -/
def zeroTruncatedB5Term (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (N i r : ℕ+)
    (H_r : (ladderLieFiltration X).subspace r)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) : RDMLevelData ι i :=
  if h : shiftIndex i r ≤ N then rdmCrossLevelTerm X hNO i r H_r (Γ (shiftIndex i r) h) else 0

/-- Repaired finite-`N` zero-truncated RHS of Eq. (13) (lines 164-179). -/
def zeroTruncatedB5RHS (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (N i : ℕ+)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) : RDMLevelData ι i :=
  zeroTruncatedB5Term X hNO N i 2 H₂ Γ + zeroTruncatedB5Term X hNO N i 3 H₃ Γ +
    zeroTruncatedB5Term X hNO N i 4 H₄ Γ + zeroTruncatedB5Term X hNO N i 5 H₅ Γ

private theorem not_shiftIndex_le_of_add_gt {N i r : ℕ+} (h : (N : ℕ) + 1 < (i : ℕ) + (r : ℕ)) :
    ¬ shiftIndex i r ≤ N := by
  rw [← PNat.coe_le_coe, coe_shiftIndex]; omega

theorem zeroTruncatedB5RHS_top (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (N : ℕ+)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) :
    zeroTruncatedB5RHS X hNO N N H₂ H₃ H₄ H₅ Γ = 0 := by
  have h2 : ¬ shiftIndex N 2 ≤ N := not_shiftIndex_le_of_add_gt (by simp)
  have h3 : ¬ shiftIndex N 3 ≤ N := not_shiftIndex_le_of_add_gt (by simp)
  have h4 : ¬ shiftIndex N 4 ≤ N := not_shiftIndex_le_of_add_gt (by simp)
  have h5 : ¬ shiftIndex N 5 ≤ N := not_shiftIndex_le_of_add_gt (by simp)
  simp [zeroTruncatedB5RHS, zeroTruncatedB5Term, h2, h3, h4, h5]

theorem zeroTruncatedB5RHS_sub_one (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {N : ℕ+} (hN : 2 ≤ N)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) :
    let i : ℕ+ := ⟨(N : ℕ) - 1, by
      have hN2 := (PNat.coe_le_coe 2 N).2 hN
      rw [PNat.val_ofNat] at hN2; omega⟩
    have hi2 : shiftIndex i 2 ≤ N := by
      have hN2 := (PNat.coe_le_coe 2 N).2 hN
      rw [PNat.val_ofNat] at hN2
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 1 + 2 - 1 ≤ (N : ℕ)
      omega
    zeroTruncatedB5RHS X hNO N i H₂ H₃ H₄ H₅ Γ =
      rdmCrossLevelTerm X hNO i 2 H₂ (Γ (shiftIndex i 2) hi2) := by
  intro i hi2
  have hN2 := (PNat.coe_le_coe 2 N).2 hN
  rw [PNat.val_ofNat] at hN2
  have h3 : ¬ shiftIndex i 3 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 1) + 3; omega)
  have h4 : ¬ shiftIndex i 4 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 1) + 4; omega)
  have h5 : ¬ shiftIndex i 5 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 1) + 5; omega)
  simp only [zeroTruncatedB5RHS, zeroTruncatedB5Term, dite_eq_left hi2, dite_eq_right h3,
    dite_eq_right h4, dite_eq_right h5, add_zero]

theorem zeroTruncatedB5RHS_sub_two (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {N : ℕ+} (hN : 3 ≤ N)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) :
    let i : ℕ+ := ⟨(N : ℕ) - 2, by
      have hN3 := (PNat.coe_le_coe 3 N).2 hN
      rw [PNat.val_ofNat] at hN3; omega⟩
    have hi2 : shiftIndex i 2 ≤ N := by
      have hN3 := (PNat.coe_le_coe 3 N).2 hN
      rw [PNat.val_ofNat] at hN3
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 2 + 2 - 1 ≤ (N : ℕ)
      omega
    have hi3 : shiftIndex i 3 ≤ N := by
      have hN3 := (PNat.coe_le_coe 3 N).2 hN
      rw [PNat.val_ofNat] at hN3
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 2 + 3 - 1 ≤ (N : ℕ)
      omega
    zeroTruncatedB5RHS X hNO N i H₂ H₃ H₄ H₅ Γ =
      rdmCrossLevelTerm X hNO i 2 H₂ (Γ (shiftIndex i 2) hi2) +
        rdmCrossLevelTerm X hNO i 3 H₃ (Γ (shiftIndex i 3) hi3) := by
  intro i hi2 hi3
  have hN3 := (PNat.coe_le_coe 3 N).2 hN
  rw [PNat.val_ofNat] at hN3
  have h4 : ¬ shiftIndex i 4 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 2) + 4; omega)
  have h5 : ¬ shiftIndex i 5 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 2) + 5; omega)
  simp only [zeroTruncatedB5RHS, zeroTruncatedB5Term, dite_eq_left hi2, dite_eq_left hi3,
    dite_eq_right h4, dite_eq_right h5, add_zero]

theorem zeroTruncatedB5RHS_sub_three (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {N : ℕ+} (hN : 4 ≤ N)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) :
    let i : ℕ+ := ⟨(N : ℕ) - 3, by
      have hN4 := (PNat.coe_le_coe 4 N).2 hN
      rw [PNat.val_ofNat] at hN4; omega⟩
    have hi2 : shiftIndex i 2 ≤ N := by
      have hN4 := (PNat.coe_le_coe 4 N).2 hN
      rw [PNat.val_ofNat] at hN4
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 3 + 2 - 1 ≤ (N : ℕ)
      omega
    have hi3 : shiftIndex i 3 ≤ N := by
      have hN4 := (PNat.coe_le_coe 4 N).2 hN
      rw [PNat.val_ofNat] at hN4
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 3 + 3 - 1 ≤ (N : ℕ)
      omega
    have hi4 : shiftIndex i 4 ≤ N := by
      have hN4 := (PNat.coe_le_coe 4 N).2 hN
      rw [PNat.val_ofNat] at hN4
      rw [← PNat.coe_le_coe, coe_shiftIndex, PNat.val_ofNat]
      change (N : ℕ) - 3 + 4 - 1 ≤ (N : ℕ)
      omega
    zeroTruncatedB5RHS X hNO N i H₂ H₃ H₄ H₅ Γ =
      rdmCrossLevelTerm X hNO i 2 H₂ (Γ (shiftIndex i 2) hi2) +
        rdmCrossLevelTerm X hNO i 3 H₃ (Γ (shiftIndex i 3) hi3) +
        rdmCrossLevelTerm X hNO i 4 H₄ (Γ (shiftIndex i 4) hi4) := by
  intro i hi2 hi3 hi4
  have hN4 := (PNat.coe_le_coe 4 N).2 hN
  rw [PNat.val_ofNat] at hN4
  have h5 : ¬ shiftIndex i 5 ≤ N := not_shiftIndex_le_of_add_gt (by
    rw [PNat.val_ofNat]; change (N : ℕ) + 1 < ((N : ℕ) - 3) + 5; omega)
  simp only [zeroTruncatedB5RHS, zeroTruncatedB5Term, dite_eq_left hi2, dite_eq_left hi3,
    dite_eq_left hi4, dite_eq_right h5, add_zero]

theorem zeroTruncatedB5RHS_one (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {N : ℕ+} (hN : 5 ≤ N)
    (H₂ : (ladderLieFiltration X).subspace 2) (H₃ : (ladderLieFiltration X).subspace 3)
    (H₄ : (ladderLieFiltration X).subspace 4) (H₅ : (ladderLieFiltration X).subspace 5)
    (Γ : ∀ j : ℕ+, j ≤ N → LinearMap.range (rdmEncoding X j)) :
    have hi2 : shiftIndex 1 2 ≤ N :=
      (shiftIndex_one_left 2).symm ▸ (by decide : (2 : ℕ+) ≤ 5).trans hN
    have hi3 : shiftIndex 1 3 ≤ N :=
      (shiftIndex_one_left 3).symm ▸ (by decide : (3 : ℕ+) ≤ 5).trans hN
    have hi4 : shiftIndex 1 4 ≤ N :=
      (shiftIndex_one_left 4).symm ▸ (by decide : (4 : ℕ+) ≤ 5).trans hN
    have hi5 : shiftIndex 1 5 ≤ N := (shiftIndex_one_left 5).symm ▸ hN
    zeroTruncatedB5RHS X hNO N 1 H₂ H₃ H₄ H₅ Γ =
      rdmCrossLevelTerm X hNO 1 2 H₂ (Γ (shiftIndex 1 2) hi2) +
        rdmCrossLevelTerm X hNO 1 3 H₃ (Γ (shiftIndex 1 3) hi3) +
        rdmCrossLevelTerm X hNO 1 4 H₄ (Γ (shiftIndex 1 4) hi4) +
        rdmCrossLevelTerm X hNO 1 5 H₅ (Γ (shiftIndex 1 5) hi5) := by
  intro hi2 hi3 hi4 hi5
  simp only [zeroTruncatedB5RHS, zeroTruncatedB5Term, dite_eq_left hi2, dite_eq_left hi3,
    dite_eq_left hi4, dite_eq_left hi5]

/-- Erratum witness for lines 166-176: for `N = 5`, `shiftIndex 4 2 = 5 ≠ 2`,
`shiftIndex 3 3 = 5 ≠ 3`, and on `EuclideanSpace ℂ (Fin 2)` the true `N - 1` RHS equals
`-Complex.I ≠ 0` at `(1, 0)`. -/
theorem erratum_printed_zero_truncation_level_mismatch :
    shiftIndex 4 2 = 5 ∧ shiftIndex 4 2 ≠ 2 ∧ shiftIndex 3 3 = 5 ∧ shiftIndex 3 3 ≠ 3 ∧
      let Q := EuclideanSpace ℂ (Fin 2)
      ∃ (X : Unit → (Q →L[ℂ] Q)) (hNO : IsNormalOrderable X)
        (ρ : HermitianTraceClass Q) (H₂ : (ladderLieFiltration X).subspace 2),
        IsDensityState ρ.toTraceClassEnd ∧
        let Γ_5 : LinearMap.range (rdmEncoding X (shiftIndex 4 2)) :=
          ⟨rdmEncoding X (shiftIndex 4 2)
            (levelQuotientMk (ladderLieFiltration X) (shiftIndex 4 2) ρ),
            LinearMap.mem_range_self _ _⟩
        rdmCrossLevelTerm X hNO 4 2 H₂ Γ_5 1 0 (by decide) Fin.elim0 (fun _ ↦ ()) =
          -Complex.I := by
  refine ⟨by rw [← PNat.coe_inj, coe_shiftIndex]; simp only [PNat.val_ofNat],
    by rw [ne_eq, ← PNat.coe_inj, coe_shiftIndex]; simp only [PNat.val_ofNat]; decide,
    by rw [← PNat.coe_inj, coe_shiftIndex]; simp only [PNat.val_ofNat],
    by rw [ne_eq, ← PNat.coe_inj, coe_shiftIndex]; simp only [PNat.val_ofNat]; decide, ?_⟩
  let H₂_op : HermitianOp QubitSpace := ⟨qubitStepX () + adjoint (qubitStepX ()), by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, ContinuousLinearMap.adjoint_adjoint,
      add_comm]⟩
  have hH₂ : H₂_op ∈ (ladderLieFiltration qubitStepX).subspace 2 := by
    rw [ladderLieFiltration_subspace, mem_ladderPolySubspace_iff]
    change qubitStepX () + adjoint (qubitStepX ()) ∈ opPolySubmodule qubitStepX ((2 : ℕ) - 1)
    have h1 : qubitStepX () ∈ opPolySubmodule qubitStepX 1 := by
      simpa [opWord_cons] using
        opWord_mem_opPolySubmodule qubitStepX (w := [((), false)]) (k := 1) (by decide)
    have h2 : adjoint (qubitStepX ()) ∈ opPolySubmodule qubitStepX 1 := by
      simpa [opWord_cons, ContinuousLinearMap.star_eq_adjoint] using
        opWord_mem_opPolySubmodule qubitStepX (w := [((), true)]) (k := 1) (by decide)
    exact add_mem h1 h2
  let ρ := HermitianTraceClass.rankOneSelf qE0
  have hρ_dens : IsDensityState ρ.toTraceClassEnd :=
    HermitianTraceClass.toTraceClassEnd_rankOneSelf qE0 ▸ isDensityState_traceClassRankOne qE0_norm
  refine ⟨qubitStepX, isNormalOrderable_qubitStepX, ρ, ⟨H₂_op, hH₂⟩, hρ_dens, ?_⟩
  intro Γ_5
  rw [rdmCrossLevelTerm_eq_neg_I_trace_commutator qubitStepX isNormalOrderable_qubitStepX 4 2
    ⟨H₂_op, hH₂⟩ ρ Γ_5 rfl 1 0 (by decide) Fin.elim0 (fun _ ↦ ())]
  have hM : normalOrderedMonomial qubitStepX (Fin.elim0 : Fin 0 → Unit) (fun _ : Fin 1 ↦ ()) =
      qubitStepX () := by simp [normalOrderedMonomial]
  have hcomm : qubitStepX () * H₂_op.op - H₂_op.op * qubitStepX () =
      rankOne ℂ qE0 qE0 - rankOne ℂ qE1 qE1 := by
    apply ContinuousLinearMap.ext; intro x
    simp [H₂_op, qubitStepX, mul_apply_eq_comp, adjoint_rankOne, rankOne_apply,
      qE0_norm, qE1_norm, qInner_10]
  have hmul : mulRightCLM (rankOne ℂ qE0 qE0 - rankOne ℂ qE1 qE1) ρ.toTraceClassEnd =
      traceClassRankOne qE0 qE0 := by
    apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
    simp [ρ, toContinuousLinearMap_mulRightCLM, rankOne_apply, qE0_norm, qInner_01]
  rw [hM, hcomm, hmul, traceClassTraceCLM_traceClassRankOne, qInner_00, mul_one]

/-- Mean-field cluster expansion approximation (Eq. `above`, line 182). -/
def meanFieldClusterRDM (γ10 : ι → ℂ) {m n : ℕ} (i' : Fin n → ι) (i : Fin m → ι) : ℂ :=
  (∏ b : Fin n, star (γ10 (i' b))) * (∏ a : Fin m, γ10 (i a))

theorem meanFieldClusterRDM_def (γ10 : ι → ℂ) {m n : ℕ} (i' : Fin n → ι) (i : Fin m → ι) :
    meanFieldClusterRDM γ10 i' i =
      (∏ b : Fin n, star (γ10 (i' b))) * (∏ a : Fin m, γ10 (i a)) := (rfl)

@[simp]
theorem meanFieldClusterRDM_one_zero (γ10 : ι → ℂ) (α : ι) :
    meanFieldClusterRDM γ10 Fin.elim0 (fun _ : Fin 1 ↦ α) = γ10 α := by
  simp [meanFieldClusterRDM_def]

@[simp]
theorem meanFieldClusterRDM_zero_one (γ10 : ι → ℂ) (α : ι) :
    meanFieldClusterRDM γ10 (fun _ : Fin 1 ↦ α) Fin.elim0 = star (γ10 α) := by
  simp [meanFieldClusterRDM_def]

/-- Mixed-state discrepancy for the `N = 1` mean-field cluster expansion on `ℂ²`:
`ρ_mix = (1/2)|0⟩⟨0| + (1/2)|1⟩⟨1|` has `Γ^{(1,0)} = 0` so cluster gives `0`, while
`Γ^{(1,1)} = 1/2 ≠ 0`. -/
theorem meanFieldClusterRDM_mixed_state_discrepancy :
    let Q := EuclideanSpace ℂ (Fin 2)
    ∃ (X : Unit → (Q →L[ℂ] Q)) (ρ : HermitianTraceClass Q),
      ρ ∈ phaseSpaceCone Q ∧ IsDensityState ρ.toTraceClassEnd ∧
      reducedDensityMatrix X ρ Fin.elim0 (fun _ : Fin 1 ↦ ()) = 0 ∧
      meanFieldClusterRDM
        (fun α ↦ reducedDensityMatrix X ρ Fin.elim0 (fun _ : Fin 1 ↦ α))
        (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ()) = 0 ∧
      reducedDensityMatrix X ρ (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ()) = (2⁻¹ : ℂ) := by
  let ρ : HermitianTraceClass QubitSpace :=
    (2⁻¹ : ℝ) • HermitianTraceClass.rankOneSelf qE0 +
      (2⁻¹ : ℝ) • HermitianTraceClass.rankOneSelf qE1
  have hρ_cone : ρ ∈ phaseSpaceCone QubitSpace :=
    add_mem_phaseSpaceCone
      (smul_mem_phaseSpaceCone (rankOneSelf_mem_phaseSpaceCone qE0) (by positivity))
      (smul_mem_phaseSpaceCone (rankOneSelf_mem_phaseSpaceCone qE1) (by positivity))
  have hrsmul : ∀ (r : ℝ) (σ : TraceClassEnd QubitSpace), r • σ = (r : ℂ) • σ := fun r σ ↦ by
    rw [← algebraMap_smul ℂ r σ, Complex.coe_algebraMap]
  have htr : traceClassTraceCLM ℂ QubitSpace ρ.toTraceClassEnd = 1 := by
    have h0 : traceClassTraceCLM ℂ QubitSpace (HermitianTraceClass.rankOneSelf qE0).toTraceClassEnd
        = 1 := by simp [qE0_norm]
    have h1 : traceClassTraceCLM ℂ QubitSpace (HermitianTraceClass.rankOneSelf qE1).toTraceClassEnd
        = 1 := by simp [qE1_norm]
    simp only [ρ, HermitianTraceClass.toTraceClassEnd_add,
      HermitianTraceClass.toTraceClassEnd_smul, hrsmul, map_add, map_smul, h0, h1]
    norm_num
  have hρ_dens : IsDensityState ρ.toTraceClassEnd :=
    isDensityState_iff.2 ⟨mem_phaseSpaceCone_iff.1 hρ_cone, htr⟩
  have h10_val : reducedDensityMatrix qubitStepX ρ Fin.elim0 (fun _ : Fin 1 ↦ ()) = 0 := by
    have hm₀ : mulRightCLM (qubitStepX ()) (HermitianTraceClass.rankOneSelf qE0).toTraceClassEnd =
        traceClassRankOne qE0 qE1 := by
      apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
      simp [qubitStepX, toContinuousLinearMap_mulRightCLM, rankOne_apply, qE0_norm]
    have hm₁ : mulRightCLM (qubitStepX ()) (HermitianTraceClass.rankOneSelf qE1).toTraceClassEnd =
        0 := by
      apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
      simp [qubitStepX, toContinuousLinearMap_mulRightCLM, rankOne_apply, qInner_10]
    rw [reducedDensityMatrix_def]
    simp only [normalOrderedMonomial_def, List.ofFn_zero, List.map_nil, List.prod_nil, one_mul,
      List.ofFn_succ, List.map_cons, List.prod_cons, mul_one, ρ,
      HermitianTraceClass.toTraceClassEnd_add, HermitianTraceClass.toTraceClassEnd_smul,
      hrsmul, map_add, map_smul, hm₀, hm₁, smul_zero, add_zero,
      traceClassTraceCLM_traceClassRankOne, qInner_10, smul_zero]
  have h11_val : reducedDensityMatrix qubitStepX ρ (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ()) =
      (2⁻¹ : ℂ) := by
    have hmon : normalOrderedMonomial qubitStepX (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ()) =
        rankOne ℂ qE1 qE1 := by
      apply ContinuousLinearMap.ext; intro x
      rw [normalOrderedMonomial_def]
      simp [mul_apply_eq_comp, qubitStepX, adjoint_rankOne, rankOne_apply, qE0_norm]
    have hm₀ : mulRightCLM (rankOne ℂ qE1 qE1)
        (HermitianTraceClass.rankOneSelf qE0).toTraceClassEnd = 0 := by
      apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
      simp [toContinuousLinearMap_mulRightCLM, rankOne_apply, qInner_01]
    have hm₁ : mulRightCLM (rankOne ℂ qE1 qE1)
        (HermitianTraceClass.rankOneSelf qE1).toTraceClassEnd = traceClassRankOne qE1 qE1 := by
      apply OperatorGauge.Carrier.ext; apply ContinuousLinearMap.ext; intro x
      simp [toContinuousLinearMap_mulRightCLM, rankOne_apply, qE1_norm]
    rw [reducedDensityMatrix_def, hmon]
    simp only [ρ, HermitianTraceClass.toTraceClassEnd_add,
      HermitianTraceClass.toTraceClassEnd_smul, hrsmul, map_add, map_smul, hm₀, hm₁,
      smul_zero, zero_add, traceClassTraceCLM_traceClassRankOne, qInner_11, smul_eq_mul, mul_one]
    norm_num
  exact ⟨qubitStepX, ρ, hρ_cone, hρ_dens, h10_val, by simp [meanFieldClusterRDM_def, h10_val],
    h11_val⟩

/-- Explicit `ℝ`-linear map factoring `𝓗 : α → B_N` through `LinearMap.range (rdmEncoding X N)`
(Section 5, lines 227-238). -/
def observableFamilyFactorMap (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X) (N : ℕ+)
    {α : Type w} (𝓗 : α → HermitianOp H) (h𝓗 : ∀ x, 𝓗 x ∈ ladderPolySubspace X N) :
    LinearMap.range (rdmEncoding X N) →ₗ[ℝ] (α → ℝ) where
  toFun Γ x := levelObservableEval (ladderLieFiltration X) N
    ⟨𝓗 x, (ladderLieFiltration_subspace X N).symm ▸ h𝓗 x⟩
    ((rdmEncodingEquivRange X hNO N).symm Γ)
  map_add' _ _ := funext fun x ↦ by rw [map_add, map_add]; rfl
  map_smul' _ _ := funext fun x ↦ by rw [map_smul, map_smul]; rfl

theorem observableFamilyFactorMap_eval (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    (N : ℕ+) {α : Type w} (𝓗 : α → HermitianOp H) (h𝓗 : ∀ x, 𝓗 x ∈ ladderPolySubspace X N)
    (ρ : HermitianTraceClass H) (x : α) :
    observableFamilyFactorMap X hNO N 𝓗 h𝓗
        ⟨rdmEncoding X N (levelQuotientMk (ladderLieFiltration X) N ρ),
          LinearMap.mem_range_self _ _⟩ x = tracePairing ρ (𝓗 x) := by
  dsimp [observableFamilyFactorMap]
  rw [rdmEncodingEquivRange_symm_mk, levelObservableEval_mk]

/-- **Section 5 energy density factorization (line 232)**: `⟨ρ, 𝓗 x⟩ = F(Γ_5[ρ]) x`. -/
theorem energyDensity_factors_through_gamma5 (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {α : Type w} (𝓗 : α → HermitianOp H) (h𝓗 : ∀ x, 𝓗 x ∈ ladderPolySubspace X 5) :
    ∃ F : LinearMap.range (rdmEncoding X 5) →ₗ[ℝ] (α → ℝ),
      ∀ (ρ : HermitianTraceClass H) (x : α),
        F ⟨rdmEncoding X 5 (levelQuotientMk (ladderLieFiltration X) 5 ρ),
          LinearMap.mem_range_self _ _⟩ x = tracePairing ρ (𝓗 x) :=
  ⟨observableFamilyFactorMap X hNO 5 𝓗 h𝓗,
    fun ρ x ↦ observableFamilyFactorMap_eval X hNO 5 𝓗 h𝓗 ρ x⟩

/-- **Section 5 free energy density factorization (line 237)**:
`⟨ρ, 𝓗_free x⟩ = F_free(Γ_3[ρ]) x`. -/
theorem freeEnergyDensity_factors_through_gamma3 (X : ι → (H →L[ℂ] H)) (hNO : IsNormalOrderable X)
    {α : Type w} (𝓗_free : α → HermitianOp H) (h𝓗 : ∀ x, 𝓗_free x ∈ ladderPolySubspace X 3) :
    ∃ F_free : LinearMap.range (rdmEncoding X 3) →ₗ[ℝ] (α → ℝ),
      ∀ (ρ : HermitianTraceClass H) (x : α),
        F_free ⟨rdmEncoding X 3 (levelQuotientMk (ladderLieFiltration X) 3 ρ),
          LinearMap.mem_range_self _ _⟩ x = tracePairing ρ (𝓗_free x) :=
  ⟨observableFamilyFactorMap X hNO 3 𝓗_free h𝓗,
    fun ρ x ↦ observableFamilyFactorMap_eval X hNO 3 𝓗_free h𝓗 ρ x⟩

end TruncationClusterAndObservables

end Papers.arxiv_2310_10940
