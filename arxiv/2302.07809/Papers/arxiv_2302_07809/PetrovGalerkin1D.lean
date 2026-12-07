module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.SPLS1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Bubble-Enriched Petrov-Galerkin Discretization (`arXiv:2302.07809`)

Formalization of Subsection 4.3 (`\ref{ssec:PGbubbles}`) of
`NotesArxivFE4CD-V2.tex` under standard Lean axioms, covering:

1. Linear independence and dimension `n - 1` of the bubble-enriched and weighted Petrov-Galerkin
   test spaces `pgTestSubspace n` and `pgWeightedTestSubspace n σ`, plus the canonical splitting
   `v_h = w_h + pgBubblePart n w_h`.
2. Generic bubble integral identities `\eqref{eq:B-prop}`, bubble-PG identities `\eqref{eq:upBh}`,
   `\eqref{eq:upBph}`, `\eqref{eq:bPG}`, right-hand-side bubble splitting, energy identity
   `\eqref{eq:vhwh}`, and a counterexample to the intermediate squared-integral typo on line 922.
3. Discrete Petrov-Galerkin formulation `\eqref{PG4model-h}` equivalence with `\eqref{PG4model-hR}`,
   Lax-Milgram well-posedness for `0 < ε + 2h/3` (including `ε = 0`), repaired linear system
   `((ε / h + 2 / 3) S + C) U = F_{PG}`, and a counterexample refuting the paper's
   `\eqref{1d-PG-ls}` coefficient `ε / h + 2h / 3`.

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v1`), Subsection 4.3
(`\ref{ssec:PGbubbles}`, lines 831–943).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureIoo01PetrovGalerkin1D :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma integral_on_meshCell_pg {n : ℕ} (hn : 1 ≤ n) (m : Fin n) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (meshNode n m.1) (meshNode n (m.1 + 1)))] g) :
    (∫ x in meshNode n m.1..meshNode n (m.1 + 1), f x) =
      ∫ x in meshNode n m.1..meshNode n (m.1 + 1), g x := by
  have hle := (meshNode_lt_succ hn m.1).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegrable_unitIntervalL2_mul_pg (g₁ g₂ : UnitIntervalL2) :
    IntervalIntegrable (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((Lp.memLp g₁).integrable_mul (Lp.memLp g₂))

private lemma intervalIntegrable_unitIntervalL2_mul_h01Rep_pg (g : UnitIntervalL2) (v : H01) :
    IntervalIntegrable (fun x ↦ (g : ℝ → ℝ) x * h01Rep v x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrable_congr ?_).mp ((Lp.memLp g).integrable_mul (Lp.memLp (h01ValueL v)))
  filter_upwards [h01ValueL_ae_eq_h01Rep v] with x hx; rw [Pi.mul_apply, hx]

/-! ### 1. Test-Space Dimension and Canonical Splitting `v_h = w_h + B_h` -/

/-- Every cell bubble vanishes at every uniform mesh node `x_k`. -/
@[simp, grind =]
theorem h01Rep_bubbleH01_node {n : ℕ} (i : Fin n) (k : ℕ) :
    h01Rep (bubbleH01 n i) (meshNode n k) = 0 := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  by_cases hk : k ≤ n
  · have hmem : meshNode n k ∈ Icc (0 : ℝ) 1 := ⟨meshNode_nonneg n k, meshNode_le_one hn hk⟩
    rw [h01Rep_bubbleH01 n i hmem, bubbleFun_def, hatFun_node hn, hatFun_node hn]
    by_cases hik : i.1 = k <;> simp [hik]
  · have hge : 1 ≤ meshNode n k := by
      rw [← meshNode_self hn]; exact meshNode_mono (by omega)
    rw [h01Rep_def, projIcc_of_right_le zero_le_one hge, ← projIcc_right zero_le_one,
      ← h01Rep_def, h01Rep_one]

/-- Linear independence of the weighted Petrov-Galerkin test basis `pgWeightedTestBasis n σ`. -/
theorem linearIndependent_pgWeightedTestBasis (n : ℕ) (σ : Fin (n - 1) → ℝ) :
    LinearIndependent ℝ (pgWeightedTestBasis n σ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj_lt := j.isLt; have hn : 1 ≤ n := by omega
  have hmem : meshNode n (j.1 + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨meshNode_nonneg n (j.1 + 1), meshNode_le_one hn (by omega)⟩
  have hj := congrArg (fun u ↦ h01Rep u (meshNode n (j.1 + 1))) hc
  rw [h01Rep_sum, h01Rep_zero_fun] at hj
  simp_rw [h01Rep_smul, pgWeightedTestBasis_def, h01Rep_add, h01Rep_smul, h01Rep_sub,
    h01Rep_bubbleH01_node, sub_zero, mul_zero, add_zero, h01Rep_hatBasisH01 n _ hmem,
    hatFun_node hn] at hj
  rw [Finset.sum_eq_single j] at hj
  · simpa using hj
  · intro k _ hkj; simp [Fin.val_ne_of_ne hkj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Exact dimension `dim V_h(σ) = n - 1` of `pgWeightedTestSubspace n σ`. -/
theorem finrank_pgWeightedTestSubspace (n : ℕ) (σ : Fin (n - 1) → ℝ) :
    Module.finrank ℝ (pgWeightedTestSubspace n σ) = n - 1 := by
  rw [pgWeightedTestSubspace_def,
    finrank_span_eq_card (linearIndependent_pgWeightedTestBasis n σ), Fintype.card_fin]

/-- Unweighted test basis `pgTestBasis n` equals `pgWeightedTestBasis n (fun _ ↦ 1)`. -/
theorem pgTestBasis_eq_pgWeightedTestBasis (n : ℕ) :
    pgTestBasis n = pgWeightedTestBasis n (fun _ ↦ 1) := by
  funext k; simp [pgTestBasis_def, pgWeightedTestBasis_def, add_sub_assoc]

/-- Linear independence of the bubble-enriched Petrov-Galerkin test basis `pgTestBasis n`. -/
theorem linearIndependent_pgTestBasis (n : ℕ) : LinearIndependent ℝ (pgTestBasis n) := by
  rw [pgTestBasis_eq_pgWeightedTestBasis]; exact linearIndependent_pgWeightedTestBasis n _

/-- Exact dimension `dim V_h = n - 1` of `pgTestSubspace n`. -/
theorem finrank_pgTestSubspace (n : ℕ) : Module.finrank ℝ (pgTestSubspace n) = n - 1 := by
  rw [pgTestSubspace_def, finrank_span_eq_card (linearIndependent_pgTestBasis n),
    Fintype.card_fin]

/-- Unique coordinate expansion of elements of `pgTestSubspace n` in `pgTestBasis n`. -/
theorem mem_pgTestSubspace_iff_existsUnique_coord (n : ℕ) (v_h : H01) :
    v_h ∈ pgTestSubspace n ↔
      ∃! β : Fin (n - 1) → ℝ, v_h = ∑ k : Fin (n - 1), β k • pgTestBasis n k := by
  constructor
  · intro hv
    rw [pgTestSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨β, rfl⟩ := hv
    refine ⟨β, rfl, fun γ hγ ↦ funext fun k ↦ ?_⟩
    have h0 : ∑ j : Fin (n - 1), (β j - γ j) • pgTestBasis n j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hγ
    exact (sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_pgTestBasis n) _ h0 k)).symm
  · rintro ⟨β, rfl, -⟩
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (pgTestSubspace_def n ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- Canonical bubble part `B_h = ∑_i (w_h(x_{i+1}) - w_h(x_i)) B_i` associated to `w_h`. -/
def pgBubblePart (n : ℕ) (w_h : H01) : H01 :=
  ∑ i : Fin n, (meshStep n * p1CellSlope n w_h i) • bubbleH01 n i

/-- Unfolding identity for `pgBubblePart`. -/
theorem pgBubblePart_def (n : ℕ) (w_h : H01) :
    pgBubblePart n w_h = ∑ i : Fin n, (meshStep n * p1CellSlope n w_h i) • bubbleH01 n i := by
  rfl

/-- Additivity of `pgBubblePart`. -/
@[simp]
theorem pgBubblePart_add (n : ℕ) (w₁ w₂ : H01) :
    pgBubblePart n (w₁ + w₂) = pgBubblePart n w₁ + pgBubblePart n w₂ := by
  simp only [pgBubblePart_def, p1CellSlope_add, mul_add, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pgBubblePart`. -/
@[simp]
theorem pgBubblePart_smul (n : ℕ) (c : ℝ) (w_h : H01) :
    pgBubblePart n (c • w_h) = c • pgBubblePart n w_h := by
  simp only [pgBubblePart_def, p1CellSlope_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, mul_smul]

/-- Vanishing of `pgBubblePart` at zero. -/
@[simp]
theorem pgBubblePart_zero (n : ℕ) : pgBubblePart n 0 = 0 := by
  simpa only [zero_smul] using pgBubblePart_smul n 0 0

/-- Every bubble part vanishes at every uniform mesh node `x_k`. -/
@[simp]
theorem h01Rep_pgBubblePart_node (n : ℕ) (w_h : H01) (k : ℕ) :
    h01Rep (pgBubblePart n w_h) (meshNode n k) = 0 := by
  simp [pgBubblePart_def]

private lemma sum_uPad_succ_smul_bubble (n : ℕ) (β : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, uPad n β (i.1 + 1) • bubbleH01 n i =
      ∑ k : Fin (n - 1), β k • bubbleH01 n ⟨k.1, by omega⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Fin.sum_univ_castSucc, Fin.val_last, uPad_self, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.val_castSucc, uPad_of_mem_eq (m + 1) β (k.1 + 1) k.1
      (by omega) (by omega) k.isLt (by omega)]; rfl

private lemma sum_uPad_smul_bubble (n : ℕ) (β : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, uPad n β i.1 • bubbleH01 n i =
      ∑ k : Fin (n - 1), β k • bubbleH01 n ⟨k.1 + 1, by omega⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Fin.sum_univ_succ, Fin.val_zero, uPad_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.val_succ, uPad_of_mem_eq (m + 1) β (k.1 + 1) k.1
      (by omega) (by omega) k.isLt (by omega)]; rfl

/-- Telescoping bubble expansion
`∑ β_k (φ_k + B_k - B_{k+1}) = ∑ β_k φ_k + ∑ (β_i - β_{i-1}) B_i` with `β_0 = β_n = 0`. -/
theorem sum_pgTestBasis_eq (n : ℕ) (β : Fin (n - 1) → ℝ) :
    ∑ k : Fin (n - 1), β k • pgTestBasis n k =
      (∑ k : Fin (n - 1), β k • hatBasisH01 n k) +
        ∑ i : Fin n, (uPad n β (i.1 + 1) - uPad n β i.1) • bubbleH01 n i := by
  simp_rw [pgTestBasis_def, add_sub_assoc, smul_add, Finset.sum_add_distrib, smul_sub, sub_smul,
    Finset.sum_sub_distrib, ← sum_uPad_succ_smul_bubble, ← sum_uPad_smul_bubble]

private lemma h01Rep_sum_hatBasisH01_eq_uPad {n : ℕ} (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ)
    {j : ℕ} (hj : j ≤ n) :
    h01Rep (∑ k : Fin (n - 1), β k • hatBasisH01 n k) (meshNode n j) = uPad n β j := by
  by_cases hj0 : j = 0
  · subst hj0; simp [meshNode_zero, h01Rep_zero, uPad_zero]
  · by_cases hjn : j = n
    · subst hjn; simp [meshNode_self hn, h01Rep_one, uPad_self]
    · rw [show j = (⟨j - 1, by omega⟩ : Fin (n - 1)).1 + 1 by dsimp; omega,
        h01Rep_sum_hatBasisH01_node, uPad_of_mem n β (by omega) (by omega)]; rfl

/-- Canonical splitting `∑ β_k (φ_k + B_k - B_{k+1}) = w_h + pgBubblePart n w_h` where
`w_h = ∑ β_k φ_k`. -/
theorem sum_pgTestBasis_eq_add_pgBubblePart (n : ℕ) (β : Fin (n - 1) → ℝ) :
    let w_h := ∑ k : Fin (n - 1), β k • hatBasisH01 n k
    ∑ k : Fin (n - 1), β k • pgTestBasis n k = w_h + pgBubblePart n w_h := by
  intro w_h; rw [sum_pgTestBasis_eq, pgBubblePart_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  rw [p1CellSlope_def, mul_div_cancel₀ _ (meshStep_pos hn).ne',
    h01Rep_sum_hatBasisH01_eq_uPad hn β (by omega),
    h01Rep_sum_hatBasisH01_eq_uPad hn β (by omega)]

/-- Basis-element splitting
`pgTestBasis n k = hatBasisH01 n k + pgBubblePart n (hatBasisH01 n k)`. -/
theorem pgTestBasis_eq_add_pgBubblePart (n : ℕ) (k : Fin (n - 1)) :
    pgTestBasis n k = hatBasisH01 n k + pgBubblePart n (hatBasisH01 n k) := by
  simpa using sum_pgTestBasis_eq_add_pgBubblePart n (Pi.single k 1)

/-- Canonical splitting characterization
`v_h ∈ pgTestSubspace n ↔ ∃ w_h ∈ p1Subspace n, v_h = w_h + pgBubblePart n w_h`. -/
theorem mem_pgTestSubspace_iff (n : ℕ) (v_h : H01) :
    v_h ∈ pgTestSubspace n ↔ ∃ w_h ∈ p1Subspace n, v_h = w_h + pgBubblePart n w_h := by
  constructor
  · intro hv
    obtain ⟨β, rfl, -⟩ := (mem_pgTestSubspace_iff_existsUnique_coord n v_h).mp hv
    exact ⟨∑ k : Fin (n - 1), β k • hatBasisH01 n k,
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n k),
      sum_pgTestBasis_eq_add_pgBubblePart n β⟩
  · rintro ⟨w_h, hw, rfl⟩
    obtain ⟨β, rfl, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n w_h).mp hw
    rw [← sum_pgTestBasis_eq_add_pgBubblePart n β]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (pgTestSubspace_def n ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- Unique canonical splitting characterization
`v_h ∈ pgTestSubspace n ↔ ∃! w_h ∈ p1Subspace n, v_h = w_h + pgBubblePart n w_h`. -/
theorem mem_pgTestSubspace_iff_existsUnique (n : ℕ) (v_h : H01) :
    v_h ∈ pgTestSubspace n ↔
      ∃! w_h : H01, w_h ∈ p1Subspace n ∧ v_h = w_h + pgBubblePart n w_h := by
  constructor
  · intro hv
    obtain ⟨w_h, hw, rfl⟩ := (mem_pgTestSubspace_iff n v_h).mp hv
    refine ⟨w_h, ⟨hw, rfl⟩, fun w' ⟨hw', hEq⟩ ↦ ?_⟩
    obtain ⟨U, rfl, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n w_h).mp hw
    obtain ⟨U', rfl, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n w').mp hw'
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • hatBasisH01 n k) ?_
    have hk := congrArg (fun u ↦ h01Rep u (meshNode n (k.1 + 1))) hEq
    simpa only [h01Rep_add, h01Rep_pgBubblePart_node, add_zero,
      h01Rep_sum_hatBasisH01_node] using hk.symm
  · rintro ⟨w_h, ⟨hw, hEq⟩, -⟩; exact (mem_pgTestSubspace_iff n v_h).mpr ⟨w_h, hw, hEq⟩

/-! ### 2. Generic Bubble `\eqref{eq:B-prop}` and Bubble-PG Identities -/

/-- Generic quadratic bubble `B(x) = 4 / (b - a)^2 (x - a)(b - x)` on `[a, b]`. -/
def genericBubble (a b x : ℝ) : ℝ := (4 / (b - a) ^ 2) * (x - a) * (b - x)

/-- Unfolding identity for `genericBubble`. -/
theorem genericBubble_def (a b x : ℝ) :
    genericBubble a b x = (4 / (b - a) ^ 2) * (x - a) * (b - x) := by rfl

/-- Derivative of `genericBubble a b`. -/
theorem hasDerivAt_genericBubble (a b x : ℝ) :
    HasDerivAt (genericBubble a b) ((4 / (b - a) ^ 2) * (a + b - 2 * x)) x := by
  have h2 : HasDerivAt (fun s ↦ b - s) (-1) x := by
    simpa using (hasDerivAt_const x b).fun_sub (hasDerivAt_id' x)
  exact ((((hasDerivAt_id' x).sub_const a).const_mul (4 / (b - a) ^ 2)).mul h2).congr_deriv
    (by ring)

/-- First identity in `\eqref{eq:B-prop}`: `∫_a^b B(x) dx = 2(b - a) / 3`. -/
theorem integral_genericBubble {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, genericBubble a b x = 2 * (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hcont : Continuous (genericBubble a b) := by
    rw [show genericBubble a b = fun x ↦ (4 / (b - a) ^ 2) * (x - a) * (b - x) from rfl]
    fun_prop
  have hprim : ∀ t, HasDerivAt
      (fun s ↦ (4 / (b - a) ^ 2) * ((b - a) * (s - a) ^ 2 / 2 - (s - a) ^ 3 / 3))
      (genericBubble a b t) t := fun t ↦
    ((((((hasDerivAt_id' t).sub_const a).pow 2).const_mul (b - a)).div_const 2).sub
      ((((hasDerivAt_id' t).sub_const a).pow 3).div_const 3)).const_mul
      (4 / (b - a) ^ 2) |>.congr_deriv (by rw [genericBubble_def]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (hcont.intervalIntegrable a b)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_zero, mul_div_assoc]; field_simp [hba]; ring

/-- Second identity in `\eqref{eq:B-prop}`: `∫_a^b B'(x) dx = 0`. -/
theorem integral_deriv_genericBubble (a b : ℝ) :
    ∫ x in a..b, deriv (genericBubble a b) x = 0 := by
  have hder : deriv (genericBubble a b) = fun t ↦ (4 / (b - a) ^ 2) * (a + b - 2 * t) :=
    funext fun t ↦ (hasDerivAt_genericBubble a b t).deriv
  have hcont : Continuous (deriv (genericBubble a b)) := by rw [hder]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hasDerivAt_genericBubble a b t).congr_deriv (congrFun hder t).symm)
    (hcont.intervalIntegrable a b)]
  simp [genericBubble_def]

/-- Third identity in `\eqref{eq:B-prop}`: `∫_a^b (B'(x))^2 dx = 16 / (3 (b - a))`. -/
theorem integral_deriv_genericBubble_sq {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (deriv (genericBubble a b) x) ^ 2 = 16 / (3 * (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hder : deriv (genericBubble a b) = fun t ↦ (4 / (b - a) ^ 2) * (a + b - 2 * t) :=
    funext fun t ↦ (hasDerivAt_genericBubble a b t).deriv
  have hcont : Continuous (fun t ↦ (deriv (genericBubble a b) t) ^ 2) := by rw [hder]; fun_prop
  have hprim : ∀ t, HasDerivAt (fun s ↦ -(8 / (3 * (b - a) ^ 4)) * (a + b - 2 * s) ^ 3)
      ((deriv (genericBubble a b) t) ^ 2) t := fun t ↦
    ((((hasDerivAt_id' t).const_mul 2).const_sub (a + b)).pow 3 |>.const_mul
      (-(8 / (3 * (b - a) ^ 4)))).congr_deriv (by rw [hder]; dsimp only; field_simp [hba]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (hcont.intervalIntegrable a b),
    show a + b - 2 * b = -(b - a) by ring, show a + b - 2 * a = b - a by ring]
  field_simp [hba]; ring

private lemma intervalIntegral_mul_bubbleFun_cell_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {i m : Fin n} (hmi : m ≠ i) (g : ℝ → ℝ) :
    ∫ x in meshNode n m.1..meshNode n (m.1 + 1), g x * bubbleFun n i x = 0 := by
  rw [intervalIntegral.integral_of_le (meshNode_lt_succ hn m.1).le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [bubbleFun_eq_indicator hn i x,
    Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne hmi) hx), mul_zero]

private lemma inner_p1Subspace_eq_sum_slope {n : ℕ} (hn : 1 ≤ n) {u_h w_h : H01}
    (hu : u_h ∈ p1Subspace n) (hw : w_h ∈ p1Subspace n) :
    ⟪u_h, w_h⟫_ℝ = ∑ i : Fin n, meshStep n * p1CellSlope n u_h i * p1CellSlope n w_h i := by
  rw [← h01InnerForm_apply, h01InnerForm_eq_intervalIntegral,
    ← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_pg _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_on_meshCell_pg hn i (g := fun _ ↦ p1CellSlope n u_h i * p1CellSlope n w_h i) (by
      filter_upwards [p1Subspace_coe_ae_eq_slope hn hu i,
        p1Subspace_coe_ae_eq_slope hn hw i] with x hxu hxw
      change ((u_h : UnitIntervalL2) : ℝ → ℝ) x * ((w_h : UnitIntervalL2) : ℝ → ℝ) x = _
      rw [show ((u_h : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n u_h i from hxu,
        show ((w_h : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n w_h i from hxw]),
    intervalIntegral.integral_const, smul_eq_mul, meshNode_succ_sub]; ring

private lemma convectionForm_bubbleH01_p1Subspace {n : ℕ} (hn : 1 ≤ n) {u_h : H01}
    (hu : u_h ∈ p1Subspace n) (i : Fin n) :
    convectionForm (bubbleH01 n i) u_h = p1CellSlope n u_h i * (2 * meshStep n / 3) := by
  rw [convectionForm_eq_intervalIntegral, ← sum_intervalIntegral_mesh hn
      (intervalIntegrable_unitIntervalL2_mul_h01Rep_pg (u_h : UnitIntervalL2) (bubbleH01 n i)),
    Finset.sum_eq_single i]
  · have hle := (meshNode_lt_succ hn i.1).le
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (g := fun x ↦ p1CellSlope n u_h i * bubbleFun n i x) (by
        filter_upwards [p1Subspace_coe_ae_eq_slope hn hu i,
          ae_restrict_mem measurableSet_Ioo] with x hx hxm
        change ((u_h : UnitIntervalL2) : ℝ → ℝ) x * h01Rep (bubbleH01 n i) x = _
        rw [show ((u_h : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n u_h i from hx,
          h01Rep_bubbleH01 n i (Icc_subset_Icc (meshNode_nonneg n i.1)
            (meshNode_le_one hn i.isLt) (Ioo_subset_Icc_self hxm))]),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      cellIntegral_bubbleFun n i]
  · intro m _ hmi
    rw [integral_on_meshCell_pg hn m (g := fun x ↦ (u_h : ℝ → ℝ) x * bubbleFun n i x) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        change ((u_h : UnitIntervalL2) : ℝ → ℝ) x * h01Rep (bubbleH01 n i) x = _
        rw [h01Rep_bubbleH01 n i (Icc_subset_Icc (meshNode_nonneg n m.1)
          (meshNode_le_one hn m.isLt) (Ioo_subset_Icc_self hx))]),
      intervalIntegral_mul_bubbleFun_cell_eq_zero hn hmi]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Bubble-convection identity `\eqref{eq:upBh}`: `(u_h', B_h) = (2h / 3) (u_h', w_h')`
for `u_h, w_h ∈ p1Subspace n`. -/
theorem convectionForm_pgBubblePart {n : ℕ} (hn : 1 ≤ n) {u_h w_h : H01}
    (hu : u_h ∈ p1Subspace n) (hw : w_h ∈ p1Subspace n) :
    convectionForm (pgBubblePart n w_h) u_h = (2 * meshStep n / 3) * ⟪u_h, w_h⟫_ℝ := by
  simp only [pgBubblePart_def, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
    convectionForm_bubbleH01_p1Subspace hn hu, inner_p1Subspace_eq_sum_slope hn hu hw,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Bubble-gradient orthogonality `\eqref{eq:upBph}`: `⟪u_h, B_h⟫_{H_0^1} = 0` for
`u_h ∈ p1Subspace n`. -/
theorem inner_p1Subspace_pgBubblePart {n : ℕ} {u_h : H01} (hu : u_h ∈ p1Subspace n) (w_h : H01) :
    ⟪u_h, pgBubblePart n w_h⟫_ℝ = 0 := by
  rw [p1Subspace_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨j, rfl⟩
    simp only [pgBubblePart_def, inner_sum, real_inner_smul_right,
      inner_hatBasisH01_bubbleH01, mul_zero, Finset.sum_const_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]

/-- Petrov-Galerkin bilinear reduction `\eqref{eq:bPG}`:
`b_ε(w_h + B_h, u_h) = (ε + 2h/3) (u_h', w_h') + (u_h', w_h)`. -/
theorem convDiffForm_add_pgBubblePart {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {u_h w_h : H01}
    (hu : u_h ∈ p1Subspace n) (hw : w_h ∈ p1Subspace n) :
    convDiffForm ε (w_h + pgBubblePart n w_h) u_h =
      (ε + 2 * meshStep n / 3) * ⟪u_h, w_h⟫_ℝ + convectionForm w_h u_h := by
  rw [map_add, add_apply, convDiffForm_apply, convDiffForm_apply,
    inner_p1Subspace_pgBubblePart hu w_h, mul_zero, zero_add,
    convectionForm_pgBubblePart hn hu hw]
  ring

/-- Shifted-diffusion form of `\eqref{eq:bPG}`:
`b_ε(w_h + B_h, u_h) = b_{ε + 2h/3}(w_h, u_h)`. -/
theorem convDiffForm_add_pgBubblePart_eq {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {u_h w_h : H01}
    (hu : u_h ∈ p1Subspace n) (hw : w_h ∈ p1Subspace n) :
    convDiffForm ε (w_h + pgBubblePart n w_h) u_h =
      convDiffForm (ε + 2 * meshStep n / 3) w_h u_h := by
  rw [convDiffForm_add_pgBubblePart hn ε hu hw, convDiffForm_apply]

/-- Cell-sum expansion of `(f, B_h)`. -/
theorem l2Forcing_pgBubblePart_eq_sum (n : ℕ) (f : UnitIntervalL2) (w_h : H01) :
    l2Forcing f (pgBubblePart n w_h) =
      meshStep n * ∑ i : Fin n, p1CellSlope n w_h i *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (f : ℝ → ℝ) x * bubbleFun n i x := by
  rw [pgBubblePart_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  rw [map_smul, smul_eq_mul, mul_assoc]; congr 1
  have hint : IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x * bubbleFun n i x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((Lp.memLp f).integrable_mul
        (memLp_unitInterval_of_continuousOn (continuous_bubbleFun n i).continuousOn))
  rw [l2Forcing_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_congr_ae (g := fun x ↦ (f : ℝ → ℝ) x * bubbleFun n i x)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxm
          rw [h01Rep_bubbleH01 n i (Ioo_subset_Icc_self hxm)]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← sum_intervalIntegral_mesh hn hint,
    Finset.sum_eq_single i (fun m _ hmi ↦ intervalIntegral_mul_bubbleFun_cell_eq_zero hn hmi _)
      (fun h ↦ absurd (Finset.mem_univ i) h)]

/-- Integral representation `(f, B_h) = h ∫_0^1 f(x) w_h'(x) (∑_i B_i(x)) dx` for
`w_h ∈ p1Subspace n`. -/
theorem l2Forcing_pgBubblePart_eq_integral {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2)
    {w_h : H01} (hw : w_h ∈ p1Subspace n) :
    l2Forcing f (pgBubblePart n w_h) =
      meshStep n * ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x) := by
  rw [l2Forcing_pgBubblePart_eq_sum]; congr 1
  let S : ℝ → ℝ := fun x ↦ ∑ i : Fin n, bubbleFun n i x
  have hS_cont : Continuous S := by dsimp [S]; have := continuous_bubbleFun n; fun_prop
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hS_cont.continuousOn
  have hint : IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * S x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (((Lp.memLp f).integrable_mul (Lp.memLp (w_h : UnitIntervalL2))).bdd_mul
      hS_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo
        fun x hx ↦ hC x (Ioo_subset_Icc_self hx))).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply]; ring)
  rw [← sum_intervalIntegral_mesh hn hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hle := (meshNode_lt_succ hn m.1).le
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [p1Subspace_coe_ae_eq_slope hn hw m,
    ae_restrict_mem measurableSet_Ioo] with x hx hxm
  have hS_cell : S x = bubbleFun n m x := by
    dsimp [S]
    rw [Finset.sum_eq_single m (fun i _ him ↦ by
        rw [bubbleFun_eq_indicator hn i x,
          Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne him.symm) hxm)])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
  have hx' : ((w_h : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n w_h m := hx
  change _ = (f : ℝ → ℝ) x * (((w_h : UnitIntervalL2) : ℝ → ℝ) x * S x)
  rw [hx', hS_cell]; ring

/-- Right-hand-side splitting `(f, w_h + B_h) = (f, w_h) + h ∫_0^1 f w_h' (∑_i B_i) dx`. -/
theorem l2Forcing_add_pgBubblePart {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2) {w_h : H01}
    (hw : w_h ∈ p1Subspace n) :
    l2Forcing f (w_h + pgBubblePart n w_h) =
      l2Forcing f w_h + meshStep n * ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x) := by
  rw [map_add, l2Forcing_pgBubblePart_eq_integral hn f hw]

/-- Cell-sum form of the right-hand-side splitting for `l2Forcing f (w_h + pgBubblePart n w_h)`. -/
theorem l2Forcing_add_pgBubblePart_eq_sum (n : ℕ) (f : UnitIntervalL2) (w_h : H01) :
    l2Forcing f (w_h + pgBubblePart n w_h) =
      l2Forcing f w_h + meshStep n * ∑ i : Fin n, p1CellSlope n w_h i *
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (f : ℝ → ℝ) x * bubbleFun n i x := by
  rw [map_add, l2Forcing_pgBubblePart_eq_sum]

/-- Exact bubble energy `|B_h|^2 = (16 / 3) |w_h|^2` for `w_h ∈ p1Subspace n`. -/
theorem norm_pgBubblePart_sq {n : ℕ} (hn : 1 ≤ n) {w_h : H01} (hw : w_h ∈ p1Subspace n) :
    ‖pgBubblePart n w_h‖ ^ 2 = (16 / 3 : ℝ) * ‖w_h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_p1Subspace_eq_sum_slope hn hw hw, pgBubblePart_def]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n, (meshStep n * p1CellSlope n w_h i) *
        ((meshStep n * p1CellSlope n w_h j) * ⟪bubbleH01 n i, bubbleH01 n j⟫_ℝ)) =
      (meshStep n * p1CellSlope n w_h i) *
        ((meshStep n * p1CellSlope n w_h i) * (16 / (3 * meshStep n))) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_bubbleH01_eq_zero_of_ne n hji.symm, mul_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), inner_bubbleH01_self]
  simp_rw [hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh := (meshStep_pos hn).ne'; field_simp [hh]

/-- Exact energy identity `\eqref{eq:vhwh}`: `|w_h + B_h|^2 = (19 / 3) |w_h|^2` for
`w_h ∈ p1Subspace n`. -/
theorem norm_add_pgBubblePart_sq {n : ℕ} (hn : 1 ≤ n) {w_h : H01} (hw : w_h ∈ p1Subspace n) :
    ‖w_h + pgBubblePart n w_h‖ ^ 2 = (19 / 3 : ℝ) * ‖w_h‖ ^ 2 := by
  rw [norm_add_sq_real, inner_p1Subspace_pgBubblePart hw w_h, norm_pgBubblePart_sq hn hw]; ring

/-- Counterexample refuting the line-922 intermediate squared-integral typo:
`n = 2`, `w_h = hatBasisH01 2 0` gives LHS `= 8 ≠ 4 = RHS`. -/
theorem not_sum_sq_cellIntegral_eq_norm_sq :
    ¬ ∀ (n : ℕ) (w_h : H01), 1 ≤ n → w_h ∈ p1Subspace n →
      ∑ i : Fin n, (∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (w_h : ℝ → ℝ) x ^ 2) ^ 2 = ‖w_h‖ ^ 2 := by
  intro h
  have h2 := h 2 (hatBasisH01 2 0) (by omega) (hatBasisH01_mem_p1Subspace 2 0)
  have hnorm : ‖hatBasisH01 2 0‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, ← h01InnerForm_apply, h01InnerForm_hatBasisH01,
      meshStep_eq, stiffnessMatrixS_apply]; norm_num
  have hpt : ∀ k ≤ 2, h01Rep (hatBasisH01 2 0) (meshNode 2 k) = if 1 = k then 1 else 0 :=
    fun k hk ↦ by
      rw [h01Rep_hatBasisH01 2 0 ⟨meshNode_nonneg 2 k, meshNode_le_one (by omega) hk⟩,
        hatFun_node (by omega)]; rfl
  have hs0 : p1CellSlope 2 (hatBasisH01 2 0) 0 = 2 := by simp [p1CellSlope_def, hpt, meshStep_eq]
  have hs1 : p1CellSlope 2 (hatBasisH01 2 0) 1 = -2 := by simp [p1CellSlope_def, hpt, meshStep_eq]
  have hcell : ∀ i : Fin 2,
      ∫ x in meshNode 2 i.1..meshNode 2 (i.1 + 1), (hatBasisH01 2 0 : ℝ → ℝ) x ^ 2 =
        meshStep 2 * p1CellSlope 2 (hatBasisH01 2 0) i ^ 2 := fun i ↦ by
    rw [integral_on_meshCell_pg (by omega) i
        (g := fun _ ↦ p1CellSlope 2 (hatBasisH01 2 0) i ^ 2) (by
          filter_upwards [p1Subspace_coe_ae_eq_slope (by omega : 1 ≤ 2)
            (hatBasisH01_mem_p1Subspace 2 0) i] with x hx
          change ((hatBasisH01 2 0 : UnitIntervalL2) : ℝ → ℝ) x ^ 2 = _
          rw [show ((hatBasisH01 2 0 : UnitIntervalL2) : ℝ → ℝ) x =
            p1CellSlope 2 (hatBasisH01 2 0) i from hx]),
      intervalIntegral.integral_const, smul_eq_mul, meshNode_succ_sub]
  simp_rw [hcell, Fin.sum_univ_two] at h2
  rw [hnorm, hs0, hs1, meshStep_eq] at h2; norm_num at h2

/-! ### 3. Discrete Variational Formulation, Well-Posedness, and Repaired `\eqref{1d-PG-ls}` -/

/-- Bubble-enriched Petrov-Galerkin discrete variational problem `\eqref{PG4model-h}`:
`u_h ∈ p1Subspace n` and `b_ε(v_h, u_h) = (f, v_h)` for all `v_h ∈ pgTestSubspace n`. -/
def IsDiscretePG1D (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) : Prop :=
  u_h ∈ p1Subspace n ∧ ∀ v_h ∈ pgTestSubspace n, convDiffForm ε v_h u_h = l2Forcing f v_h

/-- Unfolding identity for `IsDiscretePG1D`. -/
theorem isDiscretePG1D_def (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscretePG1D n ε f u_h =
      (u_h ∈ p1Subspace n ∧ ∀ v_h ∈ pgTestSubspace n, convDiffForm ε v_h u_h = l2Forcing f v_h) :=
  by rfl

/-- Equivalence characterization of `IsDiscretePG1D`. -/
@[simp, grind =]
theorem isDiscretePG1D_iff (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscretePG1D n ε f u_h ↔
      u_h ∈ p1Subspace n ∧ ∀ v_h ∈ pgTestSubspace n, convDiffForm ε v_h u_h = l2Forcing f v_h :=
  by rfl

/-- Equivalence `\eqref{PG4model-h}` ↔ `\eqref{PG4model-hR}` reducing the Petrov-Galerkin test
space `pgTestSubspace n` to `p1Subspace n` with shifted diffusion `ε + 2h / 3`. -/
theorem isDiscretePG1D_iff_reduced {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (f : UnitIntervalL2)
    (u_h : H01) :
    IsDiscretePG1D n ε f u_h ↔
      u_h ∈ p1Subspace n ∧ ∀ w_h ∈ p1Subspace n,
        (ε + 2 * meshStep n / 3) * ⟪u_h, w_h⟫_ℝ + convectionForm w_h u_h =
          l2Forcing f (w_h + pgBubblePart n w_h) := by
  rw [isDiscretePG1D_iff]
  refine and_congr_right fun hu ↦ ⟨fun h w_h hw ↦ ?_, fun h v_h hv ↦ ?_⟩
  · rw [← convDiffForm_add_pgBubblePart hn ε hu hw]
    exact h _ ((mem_pgTestSubspace_iff n _).mpr ⟨w_h, hw, rfl⟩)
  · obtain ⟨w_h, hw, rfl⟩ := (mem_pgTestSubspace_iff n v_h).mp hv
    rw [convDiffForm_add_pgBubblePart hn ε hu hw]; exact h w_h hw

/-- Integral-RHS form of `\eqref{PG4model-h}` ↔ `\eqref{PG4model-hR}`. -/
theorem isDiscretePG1D_iff_reduced_integral {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (f : UnitIntervalL2)
    (u_h : H01) :
    IsDiscretePG1D n ε f u_h ↔
      u_h ∈ p1Subspace n ∧ ∀ w_h ∈ p1Subspace n,
        (ε + 2 * meshStep n / 3) * ⟪u_h, w_h⟫_ℝ + convectionForm w_h u_h =
          l2Forcing f w_h + meshStep n * ∫ x in (0 : ℝ)..1,
            (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x) := by
  rw [isDiscretePG1D_iff_reduced hn]
  exact and_congr_right fun _ ↦ forall₂_congr fun w_h hw ↦ by
    rw [l2Forcing_add_pgBubblePart hn f hw]

/-- Existence and uniqueness of the Petrov-Galerkin solution `\eqref{PG4model-h}` whenever
`0 < ε + 2h / 3` (covering `ε = 0` as well as `ε > 0`). -/
theorem existsUnique_isDiscretePG1D {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε + 2 * meshStep n / 3) (f : UnitIntervalL2) :
    ∃! u_h : H01, IsDiscretePG1D n ε f u_h := by
  let B : p1Subspace n →L[ℝ] p1Subspace n →L[ℝ] ℝ :=
    ((convDiffForm (ε + 2 * meshStep n / 3)).bilinearComp
      (p1Subspace n).subtypeL (p1Subspace n).subtypeL).flip
  have hcoer : IsCoercive B := ⟨ε + 2 * meshStep n / 3, hε, fun v ↦ by
    change (ε + 2 * meshStep n / 3) * ‖v‖ * ‖v‖ ≤ convDiffForm (ε + 2 * meshStep n / 3) v.1 v.1
    rw [convDiffForm_self, Submodule.norm_coe, mul_assoc, ← sq]⟩
  let lift : p1Subspace n →ₗ[ℝ] H01 :=
    { toFun := fun w ↦ w.1 + pgBubblePart n w.1
      map_add' := fun w₁ w₂ ↦ by simp only [Submodule.coe_add, pgBubblePart_add]; abel
      map_smul' := fun c w ↦ by
        simp only [SetLike.val_smul, pgBubblePart_smul, RingHom.id_apply, smul_add] }
  let ℓ : StrongDual ℝ (p1Subspace n) := (l2Forcing f).comp lift.toContinuousLinearMap
  obtain ⟨u_sub, hu_sub, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  refine ⟨u_sub.1, (isDiscretePG1D_iff_reduced hn ε f u_sub.1).mpr ⟨u_sub.2, fun w_h hw ↦ ?_⟩,
    fun u' hu' ↦ ?_⟩
  · simpa [B, ℓ, lift, convDiffForm_apply] using hu_sub ⟨w_h, hw⟩
  · obtain ⟨hu'_mem, hu'_var⟩ := (isDiscretePG1D_iff_reduced hn ε f u').mp hu'
    exact congrArg Subtype.val (huniq ⟨u', hu'_mem⟩ fun w_sub ↦ by
      simpa [B, ℓ, lift, convDiffForm_apply] using hu'_var w_sub.1 w_sub.2)

/-- Entrywise decomposition of the Petrov-Galerkin load vector `F_{PG}`. -/
theorem pgLoadVec_eq_add (n : ℕ) (f : UnitIntervalL2) (i : Fin (n - 1)) :
    pgLoadVec n f i =
      l2Forcing f (hatBasisH01 n i) +
        l2Forcing f (bubbleH01 n ⟨i.1, by omega⟩ - bubbleH01 n ⟨i.1 + 1, by omega⟩) := by
  rw [pgLoadVec_apply, pgTestBasis_def, add_sub_assoc, map_add]

/-- For unit forcing `f = 1`, the bubble corrections cancel and `F_{PG, i} = h = meshStep n`. -/
theorem pgLoadVec_const_one (n : ℕ) (i : Fin (n - 1)) :
    pgLoadVec n constOneL2 i = meshStep n := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  have hbub : ∀ m : Fin n, l2Forcing constOneL2 (bubbleH01 n m) = 2 * meshStep n / 3 := fun m ↦ by
    rw [l2Forcing_eq_intervalIntegral, ← intervalIntegral_bubbleFun n m,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [constOneL2_coe_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    rw [hx, one_mul, h01Rep_bubbleH01 n m (Ioo_subset_Icc_self hxm)]
  rw [pgLoadVec_eq_add, ← standardLoadVec_apply, standardLoadVec_const_one, map_sub, hbub, hbub,
    sub_self, add_zero]

/-- Equivalence between `\eqref{PG4model-h}` and the repaired linear system
`((ε / h + 2 / 3) S + C) U = F_{PG}` for a nodal coordinate vector `U`. -/
theorem isDiscretePG1D_sum_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2)
    (U : Fin (n - 1) → ℝ) :
    IsDiscretePG1D n ε f (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ↔
      ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
        pgLoadVec n f := by
  have humem : (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ∈ p1Subspace n :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n i)
  by_cases hn2 : 2 ≤ n
  · have hn : 1 ≤ n := by omega
    have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
    have hterm : ∀ j : Fin (n - 1),
        convDiffForm ε (pgTestBasis n j) (∑ i : Fin (n - 1), U i • hatBasisH01 n i) =
          (((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U) j := by
      intro j
      rw [pgTestBasis_eq_add_pgBubblePart,
        convDiffForm_add_pgBubblePart_eq hn ε humem (hatBasisH01_mem_p1Subspace n j), map_sum]
      simp_rw [map_smul, smul_eq_mul, convDiffForm_hatBasisH01, add_div,
        show (2 * meshStep n / 3) / meshStep n = 2 / 3 by field_simp [hh]]
      simp [Matrix.mulVec, dotProduct, mul_comm (U _)]
    have hcoord : (∀ j : Fin (n - 1),
        convDiffForm ε (pgTestBasis n j) (∑ i : Fin (n - 1), U i • hatBasisH01 n i) =
          l2Forcing f (pgTestBasis n j)) ↔
        ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
          pgLoadVec n f :=
      ⟨fun h ↦ funext fun j ↦ by rw [← hterm j, h j, pgLoadVec_apply],
       fun h j ↦ by rw [hterm j, congrFun h j, pgLoadVec_apply]⟩
    rw [isDiscretePG1D_iff]
    refine ⟨fun ⟨_, hvar⟩ ↦ hcoord.mp fun j ↦ hvar _ (pgTestSubspace_def n ▸
        Submodule.subset_span ⟨j, rfl⟩), fun hmat ↦ ⟨humem, fun v_h hv_h ↦ ?_⟩⟩
    rw [pgTestSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv_h
    obtain ⟨V, rfl⟩ := hv_h
    have hcol := hcoord.mpr hmat
    have hsum : convDiffForm ε (∑ j : Fin (n - 1), V j • pgTestBasis n j) =
        ∑ j : Fin (n - 1), V j • convDiffForm ε (pgTestBasis n j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    rw [hsum, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_apply, smul_eq_mul, hcol j, map_smul, smul_eq_mul]
  · have hemp : IsEmpty (Fin (n - 1)) := ⟨fun j ↦ by have := j.isLt; omega⟩
    refine ⟨fun _ ↦ funext fun j ↦ (hemp.false j).elim, fun _ ↦ ⟨humem, fun v_h hv_h ↦ ?_⟩⟩
    rw [pgTestSubspace_def, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hv_h
    simp [hv_h]

/-- Full equivalence between `\eqref{PG4model-h}` and the repaired linear system
`((ε / h + 2 / 3) S + C) U = F_{PG}`. -/
theorem isDiscretePG1D_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscretePG1D n ε f u_h ↔
      ∃ U : Fin (n - 1) → ℝ, u_h = ∑ i : Fin (n - 1), U i • hatBasisH01 n i ∧
        ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
          pgLoadVec n f := by
  constructor
  · intro hu
    obtain ⟨U, hU, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n u_h).mp hu.1
    exact ⟨U, hU, (isDiscretePG1D_sum_iff_matrixEq n ε f U).mp (hU ▸ hu)⟩
  · rintro ⟨U, rfl, hmat⟩; exact (isDiscretePG1D_sum_iff_matrixEq n ε f U).mpr hmat

private lemma pgMatrix_eq_convDiffMatrix {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    (ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n =
      ((ε + 2 * meshStep n / 3) / meshStep n) • stiffnessMatrixS n + convectionMatrixC n := by
  have hh : meshStep n ≠ 0 := (meshStep_pos (by omega)).ne'; congr 2; field_simp [hh]

/-- Bijectivity of `((ε / h + 2 / 3) S + C) *ᵥ ·` whenever `0 < ε + 2h / 3`. -/
theorem bijective_mulVec_pgMatrix (n : ℕ) {ε : ℝ} (hε : 0 < ε + 2 * meshStep n / 3) :
    Function.Bijective
      (((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n).mulVecLin) := by
  by_cases hn2 : 2 ≤ n
  · rw [pgMatrix_eq_convDiffMatrix hn2]; exact bijective_mulVec_convDiffMatrix n hε
  · have hemp : IsEmpty (Fin (n - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩
    exact ⟨fun _ _ _ ↦ funext fun i ↦ (hemp.false i).elim,
      fun _ ↦ ⟨0, funext fun i ↦ (hemp.false i).elim⟩⟩

/-- Invertibility (`IsUnit det`) of `(ε / h + 2 / 3) S + C` whenever `0 < ε + 2h / 3`. -/
theorem isUnit_det_pgMatrix (n : ℕ) {ε : ℝ} (hε : 0 < ε + 2 * meshStep n / 3) :
    IsUnit ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n).det := by
  by_cases hn2 : 2 ≤ n
  · rw [pgMatrix_eq_convDiffMatrix hn2]; exact isUnit_det_convDiffMatrix n hε
  · have hemp : IsEmpty (Fin (n - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩
    rw [Matrix.det_isEmpty]; exact isUnit_one

/-- Counterexample refuting the paper's `\eqref{1d-PG-ls}` coefficient `ε / h + 2h / 3`:
for `n = 2`, `ε = 1`, `f = constOneL2`, and `U = fun _ ↦ 3 / 32`, `u_h = ∑ U_i φ_i` solves
`\eqref{PG4model-h}`, whereas `((ε / h + 2h / 3) S + C) U ≠ F_{PG}`. -/
theorem exists_counterexample_paper_1d_PG_ls :
    ∃ (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (U : Fin (n - 1) → ℝ),
      2 ≤ n ∧ 0 < ε ∧
        IsDiscretePG1D n ε f (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ∧
        ((ε / meshStep n + 2 * meshStep n / 3) • stiffnessMatrixS n +
          convectionMatrixC n) *ᵥ U ≠ pgLoadVec n f := by
  let U : Fin (2 - 1) → ℝ := fun _ ↦ (3 / 32 : ℝ)
  refine ⟨2, 1, constOneL2, U, by omega, one_pos, ?_, ?_⟩
  · rw [isDiscretePG1D_sum_iff_matrixEq]; ext j
    rw [show j = ⟨0, by omega⟩ from Fin.ext (by omega), pgLoadVec_const_one]
    simp [U, Matrix.mulVec, dotProduct, meshStep_eq]; norm_num
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    rw [pgLoadVec_const_one] at h0
    simp [U, Matrix.mulVec, dotProduct, meshStep_eq] at h0; norm_num at h0

/-- Refutation of the universal equivalence claimed by `\eqref{1d-PG-ls}` with coefficient
`ε / h + 2h / 3`. -/
theorem not_paper_1d_PG_ls :
    ¬ ∀ (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (U : Fin (n - 1) → ℝ),
      2 ≤ n → 0 < ε →
        (IsDiscretePG1D n ε f (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ↔
          ((ε / meshStep n + 2 * meshStep n / 3) • stiffnessMatrixS n +
            convectionMatrixC n) *ᵥ U = pgLoadVec n f) := by
  intro h
  obtain ⟨n, ε, f, U, hn, hε, hsol, hne⟩ := exists_counterexample_paper_1d_PG_ls
  exact hne ((h n ε f U hn hε).mp hsol)

end Papers.arxiv_2302_07809

end
