module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Economic Dispatch Linear Program and Strong LP Duality

Formalization of the full hourly Economic Dispatch (ED) linear program `(1a)–(1c)` from
Section II-A of
Cardona-Vasquez, Klatzer, and Wogrin (`arXiv:2310.19369v1`), including convexity of feasible
sets, exact hourly decoupling, weak duality, complementary slackness, and strong LP duality via
`PaperLib.Optimization.LinearProgramming.StrongDuality`.

## Main declarations

- `Papers.arxiv_2310_19369.edHourlyObj`, `Papers.arxiv_2310_19369.edFullObj`,
  `Papers.arxiv_2310_19369.IsEdHourlyFeasible`, `Papers.arxiv_2310_19369.IsEdFullFeasible`,
  `Papers.arxiv_2310_19369.convex_isEdHourlyFeasible`,
  `Papers.arxiv_2310_19369.convex_isEdFullFeasible`,
  `Papers.arxiv_2310_19369.IsEdHourlyOptimal`, `Papers.arxiv_2310_19369.IsEdFullOptimal`,
  `Papers.arxiv_2310_19369.isEdFullOptimal_iff_forall_hourly`.
- `Papers.arxiv_2310_19369.edHourlyLpMatrix`, `Papers.arxiv_2310_19369.edHourlyLpRhs`,
  `Papers.arxiv_2310_19369.edHourlyLpCost`,
  `Papers.arxiv_2310_19369.isEdHourlyFeasible_iff_lpPrimalFeasible`,
  `Papers.arxiv_2310_19369.isEdHourlyOptimal_iff_lpPrimalOptimal`.
- `Papers.arxiv_2310_19369.IsEdHourlyDualFeasible`,
  `Papers.arxiv_2310_19369.edHourlyDualObj`,
  `Papers.arxiv_2310_19369.IsEdHourlyDualOptimal`,
  `Papers.arxiv_2310_19369.edHourly_weak_duality`,
  `Papers.arxiv_2310_19369.edHourly_complementary_slackness_iff`,
  `Papers.arxiv_2310_19369.exists_edHourlyDualOptimal_of_isEdHourlyOptimal`,
  `Papers.arxiv_2310_19369.exists_edHourlyOptimal_and_dualOptimal_of_feasible`.

## Source correspondence

- `bare_jrnl.tex`, Section II-A: full ED `(1a)–(1c)`, making standard LP
  non-negativity `0 ≤ nsp` explicit in `IsEdHourlyFeasible` and `IsEdFullFeasible`.

## Formalization Notes

None in `(1a)–(1c)`. (Erratum 1 on `(2a)` is formalized in `BasisAggregation.lean`.)
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open scoped Matrix

/-! ### 1. Full hourly and single-hour Economic Dispatch LP `(1a)–(1c)` -/

section HourlyAndFull
variable {G K : Type*}

/-- Single-hour Economic Dispatch cost objective `(∑ g, C g * p g) + cNsp * nsp`. -/
def edHourlyObj [Fintype G] (C : G → ℝ) (cNsp : ℝ) (p : G → ℝ) (nsp : ℝ) : ℝ :=
  (∑ g, C g * p g) + cNsp * nsp
lemma edHourlyObj_def [Fintype G] (C : G → ℝ) (cNsp : ℝ) (p : G → ℝ) (nsp : ℝ) :
    edHourlyObj C cNsp p nsp = (∑ g, C g * p g) + cNsp * nsp := rfl

/-- Full multi-hour Economic Dispatch objective `(1a)`. -/
def edFullObj [Fintype G] [Fintype K] (C : G → ℝ) (cNsp : ℝ) (p : G → K → ℝ) (nsp : K → ℝ) : ℝ :=
  (∑ g, ∑ k, C g * p g k) + ∑ k, cNsp * nsp k
lemma edFullObj_def [Fintype G] [Fintype K] (C : G → ℝ) (cNsp : ℝ) (p : G → K → ℝ)
    (nsp : K → ℝ) : edFullObj C cNsp p nsp = (∑ g, ∑ k, C g * p g k) + ∑ k, cNsp * nsp k := rfl

/-- The full Economic Dispatch objective decomposes into the sum of single-hour objectives. -/
theorem edFullObj_eq_sum_edHourlyObj [Fintype G] [Fintype K] (C : G → ℝ) (cNsp : ℝ)
    (p : G → K → ℝ) (nsp : K → ℝ) :
    edFullObj C cNsp p nsp = ∑ k, edHourlyObj C cNsp (fun g ↦ p g k) (nsp k) := by
  rw [edFullObj_def, Finset.sum_comm, ← Finset.sum_add_distrib]; rfl

/-- Single-hour Economic Dispatch feasibility: power balance, generation bounds, and `0 ≤ nsp`. -/
def IsEdHourlyFeasible [Fintype G] (D : ℝ) (pMin pMax p : G → ℝ) (nsp : ℝ) : Prop :=
  (∑ g, p g) + nsp = D ∧ (∀ g, pMin g ≤ p g ∧ p g ≤ pMax g) ∧ 0 ≤ nsp

/-- Full multi-hour Economic Dispatch feasibility (`(1b)–(1c)`), with explicit `0 ≤ nsp k`. -/
def IsEdFullFeasible [Fintype G] (D : K → ℝ) (pMin : G → ℝ) (pMax : G → K → ℝ)
    (p : G → K → ℝ) (nsp : K → ℝ) : Prop :=
  (∀ k, (∑ g, p g k) + nsp k = D k) ∧
    (∀ g k, pMin g ≤ p g k ∧ p g k ≤ pMax g k) ∧ (∀ k, 0 ≤ nsp k)

/-- Single-hour Economic Dispatch optimality: feasible and minimizing `edHourlyObj`. -/
def IsEdHourlyOptimal [Fintype G] (C : G → ℝ) (cNsp D : ℝ) (pMin pMax p : G → ℝ) (nsp : ℝ) :
    Prop := IsEdHourlyFeasible D pMin pMax p nsp ∧
  ∀ p' nsp', IsEdHourlyFeasible D pMin pMax p' nsp' →
    edHourlyObj C cNsp p nsp ≤ edHourlyObj C cNsp p' nsp'

/-- Full multi-hour Economic Dispatch optimality (`(1a)–(1c)`). -/
def IsEdFullOptimal [Fintype G] [Fintype K] (C : G → ℝ) (cNsp : ℝ) (D : K → ℝ)
    (pMin : G → ℝ) (pMax : G → K → ℝ) (p : G → K → ℝ) (nsp : K → ℝ) : Prop :=
  IsEdFullFeasible D pMin pMax p nsp ∧
    ∀ p' nsp', IsEdFullFeasible D pMin pMax p' nsp' →
      edFullObj C cNsp p nsp ≤ edFullObj C cNsp p' nsp'

section
variable [Fintype G] {C pMin pMax p : G → ℝ} {cNsp D nsp : ℝ}
@[simp, grind =] lemma isEdHourlyFeasible_iff : IsEdHourlyFeasible D pMin pMax p nsp ↔
    (∑ g, p g) + nsp = D ∧ (∀ g, pMin g ≤ p g ∧ p g ≤ pMax g) ∧ 0 ≤ nsp := .rfl
lemma IsEdHourlyFeasible.balance_eq (h : IsEdHourlyFeasible D pMin pMax p nsp) :
    (∑ g, p g) + nsp = D := h.1
lemma IsEdHourlyFeasible.lower_le (h : IsEdHourlyFeasible D pMin pMax p nsp) (g : G) :
    pMin g ≤ p g := (h.2.1 g).1
lemma IsEdHourlyFeasible.le_upper (h : IsEdHourlyFeasible D pMin pMax p nsp) (g : G) :
    p g ≤ pMax g := (h.2.1 g).2
lemma IsEdHourlyFeasible.nsp_nonneg (h : IsEdHourlyFeasible D pMin pMax p nsp) : 0 ≤ nsp := h.2.2
@[simp, grind =] lemma isEdHourlyOptimal_iff : IsEdHourlyOptimal C cNsp D pMin pMax p nsp ↔
    IsEdHourlyFeasible D pMin pMax p nsp ∧ ∀ p' nsp', IsEdHourlyFeasible D pMin pMax p' nsp' →
      edHourlyObj C cNsp p nsp ≤ edHourlyObj C cNsp p' nsp' := .rfl
lemma IsEdHourlyOptimal.isEdHourlyFeasible (h : IsEdHourlyOptimal C cNsp D pMin pMax p nsp) :
    IsEdHourlyFeasible D pMin pMax p nsp := h.1
lemma IsEdHourlyOptimal.le_obj (h : IsEdHourlyOptimal C cNsp D pMin pMax p nsp) {p' : G → ℝ}
    {nsp' : ℝ} (h' : IsEdHourlyFeasible D pMin pMax p' nsp') :
    edHourlyObj C cNsp p nsp ≤ edHourlyObj C cNsp p' nsp' := h.2 p' nsp' h'
end

section
variable [Fintype G] {C pMin : G → ℝ} {cNsp : ℝ} {D nsp : K → ℝ} {pMax p : G → K → ℝ}
@[simp, grind =] lemma isEdFullFeasible_iff : IsEdFullFeasible D pMin pMax p nsp ↔
    (∀ k, (∑ g, p g k) + nsp k = D k) ∧ (∀ g k, pMin g ≤ p g k ∧ p g k ≤ pMax g k) ∧
      (∀ k, 0 ≤ nsp k) := .rfl
lemma IsEdFullFeasible.balance_eq (h : IsEdFullFeasible D pMin pMax p nsp) (k : K) :
    (∑ g, p g k) + nsp k = D k := h.1 k
lemma IsEdFullFeasible.lower_le (h : IsEdFullFeasible D pMin pMax p nsp) (g : G) (k : K) :
    pMin g ≤ p g k := (h.2.1 g k).1
lemma IsEdFullFeasible.le_upper (h : IsEdFullFeasible D pMin pMax p nsp) (g : G) (k : K) :
    p g k ≤ pMax g k := (h.2.1 g k).2
lemma IsEdFullFeasible.nsp_nonneg (h : IsEdFullFeasible D pMin pMax p nsp) (k : K) :
    0 ≤ nsp k := h.2.2 k
/-- Full-horizon Economic Dispatch feasibility decouples hour by hour. -/
theorem isEdFullFeasible_iff_forall_hourly : IsEdFullFeasible D pMin pMax p nsp ↔
    ∀ k, IsEdHourlyFeasible (D k) pMin (fun g ↦ pMax g k) (fun g ↦ p g k) (nsp k) := by
  simp only [isEdFullFeasible_iff, isEdHourlyFeasible_iff, forall_and, forall_comm (α := G)]
@[simp, grind =] lemma isEdFullOptimal_iff [Fintype K] :
    IsEdFullOptimal C cNsp D pMin pMax p nsp ↔
    IsEdFullFeasible D pMin pMax p nsp ∧ ∀ p' nsp', IsEdFullFeasible D pMin pMax p' nsp' →
      edFullObj C cNsp p nsp ≤ edFullObj C cNsp p' nsp' := .rfl
lemma IsEdFullOptimal.isEdFullFeasible [Fintype K]
    (h : IsEdFullOptimal C cNsp D pMin pMax p nsp) : IsEdFullFeasible D pMin pMax p nsp := h.1
lemma IsEdFullOptimal.le_obj [Fintype K] (h : IsEdFullOptimal C cNsp D pMin pMax p nsp)
    {p' : G → K → ℝ} {nsp' : K → ℝ} (h' : IsEdFullFeasible D pMin pMax p' nsp') :
    edFullObj C cNsp p nsp ≤ edFullObj C cNsp p' nsp' := h.2 p' nsp' h'
end

/-- Convexity of the single-hour Economic Dispatch feasible set. -/
theorem convex_isEdHourlyFeasible [Fintype G] (D : ℝ) (pMin pMax : G → ℝ) :
    Convex ℝ {x : (G → ℝ) × ℝ | IsEdHourlyFeasible D pMin pMax x.1 x.2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isEdHourlyFeasible_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hc : ∀ c : ℝ, a * c + b * c = c := fun c ↦ by rw [← add_mul, hab, one_mul]
  have hsum : (∑ g, (a * x.1 g + b * y.1 g)) + (a * x.2 + b * y.2) =
      a * ((∑ g, x.1 g) + x.2) + b * ((∑ g, y.1 g) + y.2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  exact ⟨by rw [hsum, hx.1, hy.1, hc D], fun g ↦
    ⟨by linarith [mul_le_mul_of_nonneg_left (hx.2.1 g).1 ha,
        mul_le_mul_of_nonneg_left (hy.2.1 g).1 hb, hc (pMin g)],
      by linarith [mul_le_mul_of_nonneg_left (hx.2.1 g).2 ha,
        mul_le_mul_of_nonneg_left (hy.2.1 g).2 hb, hc (pMax g)]⟩, by nlinarith [hx.2.2, hy.2.2]⟩

/-- Convexity of the full multi-hour Economic Dispatch feasible set. -/
theorem convex_isEdFullFeasible [Fintype G] (D : K → ℝ) (pMin : G → ℝ)
    (pMax : G → K → ℝ) :
    Convex ℝ {x : (G → K → ℝ) × (K → ℝ) | IsEdFullFeasible D pMin pMax x.1 x.2} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq, isEdFullFeasible_iff_forall_hourly]; intro k
  simpa using convex_isEdHourlyFeasible (D k) pMin (fun g ↦ pMax g k)
    (x := (fun g ↦ x.1 g k, x.2 k)) (y := (fun g ↦ y.1 g k, y.2 k))
    ((isEdFullFeasible_iff_forall_hourly.mp hx) k)
    ((isEdFullFeasible_iff_forall_hourly.mp hy) k) ha hb hab

/-- Weighted-sum optimality across hours with strictly positive weights is equivalent to
periodwise hourly optimality. -/
theorem weighted_sum_hourly_optimal_iff [Fintype G] [Fintype K] {C : G → ℝ} {cNsp : ℝ}
    {W D : K → ℝ} (hW : ∀ k, 0 < W k) {pMin : G → ℝ} {pMax p : G → K → ℝ} {nsp : K → ℝ}
    (hfeas : IsEdFullFeasible D pMin pMax p nsp) :
    (∀ p' nsp', IsEdFullFeasible D pMin pMax p' nsp' →
        ∑ k, W k * edHourlyObj C cNsp (fun g ↦ p g k) (nsp k) ≤
          ∑ k, W k * edHourlyObj C cNsp (fun g ↦ p' g k) (nsp' k)) ↔
      ∀ k, IsEdHourlyOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) (fun g ↦ p g k) (nsp k) := by
  classical
  refine ⟨fun h k₀ ↦ ⟨(isEdFullFeasible_iff_forall_hourly.mp hfeas) k₀, fun p' nsp' hp' ↦ ?_⟩,
    fun h _ _ hp' ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      ((h k).le_obj ((isEdFullFeasible_iff_forall_hourly.mp hp') k)) (hW k).le⟩
  have hle := h (fun g k ↦ if k = k₀ then p' g else p g k) (fun k ↦ if k = k₀ then nsp' else nsp k)
    (isEdFullFeasible_iff_forall_hourly.mpr fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; simpa using hp'
      · simpa [hk] using (isEdFullFeasible_iff_forall_hourly.mp hfeas) k)
  have hrest : ∑ k ∈ Finset.univ.erase k₀, W k * edHourlyObj C cNsp (fun g ↦ p g k) (nsp k) =
      ∑ k ∈ Finset.univ.erase k₀, W k * edHourlyObj C cNsp
        (fun g ↦ if k = k₀ then p' g else p g k) (if k = k₀ then nsp' else nsp k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← hrest] at hle
  exact le_of_mul_le_mul_left (by simpa using le_of_add_le_add_right hle) (hW k₀)

/-- **Hourly decoupling of the full Economic Dispatch LP**. -/
theorem isEdFullOptimal_iff_forall_hourly [Fintype G] [Fintype K] {C : G → ℝ} {cNsp : ℝ}
    {D : K → ℝ} {pMin : G → ℝ} {pMax p : G → K → ℝ} {nsp : K → ℝ} :
    IsEdFullOptimal C cNsp D pMin pMax p nsp ↔
      ∀ k, IsEdHourlyOptimal C cNsp (D k) pMin (fun g ↦ pMax g k) (fun g ↦ p g k) (nsp k) :=
  ⟨fun h ↦ (weighted_sum_hourly_optimal_iff (fun _ ↦ zero_lt_one) h.isEdFullFeasible).mp
    fun _ _ hp' ↦ by simpa only [one_mul, ← edFullObj_eq_sum_edHourlyObj] using h.le_obj hp',
  fun h ↦ ⟨isEdFullFeasible_iff_forall_hourly.mpr fun k ↦ (h k).isEdHourlyFeasible,
    fun _ _ hp' ↦ by
      simp_rw [edFullObj_eq_sum_edHourlyObj]
      exact Finset.sum_le_sum fun k _ ↦
        (h k).le_obj ((isEdFullFeasible_iff_forall_hourly.mp hp') k)⟩⟩

end HourlyAndFull

/-! ### 2. Standard-form LP bridge and strong LP duality -/

section HourlyLpBridge
variable {G : Type*}

/-- Standard-form LP constraint matrix for single-hour Economic Dispatch. -/
noncomputable def edHourlyLpMatrix (G : Type*) : Matrix (Unit ⊕ G) (G ⊕ G ⊕ Unit) ℝ :=
  let _ := Classical.decEq G
  Matrix.of fun r j ↦ match r, j with
    | .inl (), .inl _ => 1 | .inl (), .inr (.inl _) => 0 | .inl (), .inr (.inr ()) => 1
    | .inr g, .inl g' => if g = g' then 1 else 0
    | .inr g, .inr (.inl g') => if g = g' then 1 else 0 | .inr _, .inr (.inr ()) => 0
/-- Standard-form LP right-hand side for single-hour Economic Dispatch. -/
def edHourlyLpRhs [Fintype G] (D : ℝ) (pMin pMax : G → ℝ) : Unit ⊕ G → ℝ :=
  Sum.elim (fun _ ↦ D - ∑ g, pMin g) (fun g ↦ pMax g - pMin g)
/-- Standard-form LP cost vector for single-hour Economic Dispatch. -/
def edHourlyLpCost (C : G → ℝ) (cNsp : ℝ) : G ⊕ G ⊕ Unit → ℝ :=
  Sum.elim C (Sum.elim (fun _ ↦ 0) (fun _ ↦ cNsp))
/-- Embeds a single-hour dispatch `(p, nsp)` into the standard-form LP primal vector. -/
def edHourlyToLpPrimal (pMin pMax p : G → ℝ) (nsp : ℝ) : G ⊕ G ⊕ Unit → ℝ :=
  Sum.elim (fun g ↦ p g - pMin g) (Sum.elim (fun g ↦ pMax g - p g) (fun _ ↦ nsp))
/-- Decodes a standard-form LP primal vector `x` back into `(p, nsp)`. -/
def edHourlyOfLpPrimal (pMin : G → ℝ) (x : G ⊕ G ⊕ Unit → ℝ) : (G → ℝ) × ℝ :=
  (fun g ↦ pMin g + x (.inl g), x (.inr (.inr ())))

section PrimalLpEquiv
variable [Fintype G]

private lemma edHourlyLpMatrix_mulVec_eq (x : G ⊕ G ⊕ Unit → ℝ) :
    (edHourlyLpMatrix G *ᵥ x) (.inl ()) = (∑ g, x (.inl g)) + x (.inr (.inr ())) ∧
      ∀ g, (edHourlyLpMatrix G *ᵥ x) (.inr g) = x (.inl g) + x (.inr (.inl g)) := by
  let _ := Classical.decEq G
  exact ⟨by simp [edHourlyLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type],
    fun g ↦ by simp [edHourlyLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩

private lemma edHourlyLpCost_dotProduct_eq (C : G → ℝ) (cNsp : ℝ) (pMin : G → ℝ)
    (x : G ⊕ G ⊕ Unit → ℝ) : edHourlyLpCost C cNsp ⬝ᵥ x + ∑ g, C g * pMin g =
      edHourlyObj C cNsp (edHourlyOfLpPrimal pMin x).1 (edHourlyOfLpPrimal pMin x).2 := by
  simp only [edHourlyLpCost, edHourlyOfLpPrimal, edHourlyObj, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  have h : ∑ g, C g * x (.inl g) + ∑ g, C g * pMin g = ∑ g, C g * (pMin g + x (.inl g)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  linarith

/-- Equivalence between single-hour ED feasibility and standard-form LP primal feasibility. -/
theorem isEdHourlyFeasible_iff_lpPrimalFeasible (D : ℝ) (pMin pMax p : G → ℝ) (nsp : ℝ) :
    IsEdHourlyFeasible D pMin pMax p nsp ↔
      LinearProgramming.IsPrimalFeasible (edHourlyLpMatrix G) (edHourlyLpRhs D pMin pMax)
        (edHourlyToLpPrimal pMin pMax p nsp) := by
  rw [isEdHourlyFeasible_iff, LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨hbal, hbnd, hnsp⟩ ↦ ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩, fun ⟨hmul, hnn⟩ ↦ ⟨?_,
      fun g ↦ ⟨sub_nonneg.mp (hnn (.inl g)), sub_nonneg.mp (hnn (.inr (.inl g)))⟩,
      hnn (.inr (.inr ()))⟩⟩
  · rcases r with ⟨⟩ | g
    · rw [(edHourlyLpMatrix_mulVec_eq _).1]; simp only [edHourlyLpRhs, edHourlyToLpPrimal,
        Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib]; linarith
    · rw [(edHourlyLpMatrix_mulVec_eq _).2]; simp [edHourlyLpRhs, edHourlyToLpPrimal]
  · rcases j with g | (g | ⟨⟩)
    exacts [sub_nonneg.mpr (hbnd g).1, sub_nonneg.mpr (hbnd g).2, hnsp]
  · have h0 := congrFun hmul (.inl ()); rw [(edHourlyLpMatrix_mulVec_eq _).1] at h0
    simp only [edHourlyLpRhs, edHourlyToLpPrimal, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_sub_distrib] at h0; linarith

private lemma isEdHourlyFeasible_ofLpPrimal {D : ℝ} {pMin pMax : G → ℝ} {x : G ⊕ G ⊕ Unit → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (edHourlyLpMatrix G) (edHourlyLpRhs D pMin pMax) x) :
    IsEdHourlyFeasible D pMin pMax (edHourlyOfLpPrimal pMin x).1 (edHourlyOfLpPrimal pMin x).2 ∧
      edHourlyToLpPrimal pMin pMax (edHourlyOfLpPrimal pMin x).1
        (edHourlyOfLpPrimal pMin x).2 = x := by
  have h0 := congrFun hx.mulVec_eq (.inl ()); rw [(edHourlyLpMatrix_mulVec_eq _).1] at h0
  have h1 : ∀ g, x (.inl g) + x (.inr (.inl g)) = pMax g - pMin g := fun g ↦ by
    simpa [edHourlyLpRhs] using (edHourlyLpMatrix_mulVec_eq x).2 g ▸ congrFun hx.mulVec_eq (.inr g)
  refine ⟨⟨by simp only [edHourlyOfLpPrimal, edHourlyLpRhs, Sum.elim_inl,
      Finset.sum_add_distrib] at h0 ⊢; linarith,
    fun g ↦ by simp only [edHourlyOfLpPrimal]; exact ⟨by linarith [hx.nonneg (.inl g)],
      by linarith [hx.nonneg (.inr (.inl g)), h1 g]⟩, hx.nonneg (.inr (.inr ()))⟩,
    funext fun j ↦ ?_⟩
  rcases j with g | (g | ⟨⟩)
  · simp [edHourlyToLpPrimal, edHourlyOfLpPrimal]
  · simp only [edHourlyToLpPrimal, edHourlyOfLpPrimal, Sum.elim_inr, Sum.elim_inl]; linarith [h1 g]
  · rfl

/-- Equivalence between single-hour ED optimality and standard-form LP primal optimality. -/
theorem isEdHourlyOptimal_iff_lpPrimalOptimal (C : G → ℝ) (cNsp D : ℝ)
    (pMin pMax p : G → ℝ) (nsp : ℝ) :
    IsEdHourlyOptimal C cNsp D pMin pMax p nsp ↔
      LinearProgramming.IsPrimalOptimal (edHourlyLpMatrix G) (edHourlyLpRhs D pMin pMax)
        (edHourlyLpCost C cNsp) (edHourlyToLpPrimal pMin pMax p nsp) := by
  rw [isEdHourlyOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    isEdHourlyFeasible_iff_lpPrimalFeasible]
  have hto : ∀ p₀ nsp₀, edHourlyLpCost C cNsp ⬝ᵥ edHourlyToLpPrimal pMin pMax p₀ nsp₀ +
      ∑ g, C g * pMin g = edHourlyObj C cNsp p₀ nsp₀ := fun _ _ ↦ by
    simpa [edHourlyOfLpPrimal, edHourlyToLpPrimal] using
      edHourlyLpCost_dotProduct_eq C cNsp pMin (edHourlyToLpPrimal pMin pMax _ _)
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' ↦ ?_, fun h p' nsp' hp' ↦ ?_⟩
  · linarith [h _ _ (isEdHourlyFeasible_ofLpPrimal hx').1, hto p nsp,
      edHourlyLpCost_dotProduct_eq C cNsp pMin x']
  · linarith [h _ ((isEdHourlyFeasible_iff_lpPrimalFeasible D pMin pMax p' nsp').mp hp'),
      hto p nsp, hto p' nsp']

end PrimalLpEquiv

/-- Dual feasibility for the single-hour Economic Dispatch LP. -/
def IsEdHourlyDualFeasible (C : G → ℝ) (cNsp : ℝ) (lam : ℝ) (muLo muHi : G → ℝ) : Prop :=
  lam ≤ cNsp ∧ (∀ g, 0 ≤ muLo g) ∧ (∀ g, 0 ≤ muHi g) ∧ (∀ g, lam + muLo g - muHi g = C g)

/-- Dual objective of the single-hour Economic Dispatch LP. -/
def edHourlyDualObj [Fintype G] (D : ℝ) (pMin pMax : G → ℝ) (lam : ℝ) (muLo muHi : G → ℝ) : ℝ :=
  lam * D + (∑ g, muLo g * pMin g) - ∑ g, muHi g * pMax g
lemma edHourlyDualObj_def [Fintype G] (D : ℝ) (pMin pMax : G → ℝ) (lam : ℝ) (muLo muHi : G → ℝ) :
    edHourlyDualObj D pMin pMax lam muLo muHi =
      lam * D + (∑ g, muLo g * pMin g) - ∑ g, muHi g * pMax g := rfl

/-- Dual optimality for the single-hour Economic Dispatch LP. -/
def IsEdHourlyDualOptimal [Fintype G] (C : G → ℝ) (cNsp D : ℝ) (pMin pMax : G → ℝ)
    (lam : ℝ) (muLo muHi : G → ℝ) : Prop :=
  IsEdHourlyDualFeasible C cNsp lam muLo muHi ∧
    ∀ lam' muLo' muHi', IsEdHourlyDualFeasible C cNsp lam' muLo' muHi' →
      edHourlyDualObj D pMin pMax lam' muLo' muHi' ≤ edHourlyDualObj D pMin pMax lam muLo muHi

section
variable {C muLo muHi : G → ℝ} {cNsp lam : ℝ}
@[simp, grind =] lemma isEdHourlyDualFeasible_iff :
    IsEdHourlyDualFeasible C cNsp lam muLo muHi ↔
      lam ≤ cNsp ∧ (∀ g, 0 ≤ muLo g) ∧ (∀ g, 0 ≤ muHi g) ∧
        (∀ g, lam + muLo g - muHi g = C g) := .rfl
lemma IsEdHourlyDualFeasible.lam_le_cNsp (h : IsEdHourlyDualFeasible C cNsp lam muLo muHi) :
    lam ≤ cNsp := h.1
lemma IsEdHourlyDualFeasible.muLo_nonneg (h : IsEdHourlyDualFeasible C cNsp lam muLo muHi) (g : G) :
    0 ≤ muLo g := h.2.1 g
lemma IsEdHourlyDualFeasible.muHi_nonneg (h : IsEdHourlyDualFeasible C cNsp lam muLo muHi) (g : G) :
    0 ≤ muHi g := h.2.2.1 g
lemma IsEdHourlyDualFeasible.stationarity_eq (h : IsEdHourlyDualFeasible C cNsp lam muLo muHi)
    (g : G) : lam + muLo g - muHi g = C g := h.2.2.2 g
end

section
variable [Fintype G] {C pMin pMax muLo muHi : G → ℝ} {cNsp D lam : ℝ}
@[simp, grind =] lemma isEdHourlyDualOptimal_iff :
    IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi ↔
      IsEdHourlyDualFeasible C cNsp lam muLo muHi ∧ ∀ lam' muLo' muHi',
        IsEdHourlyDualFeasible C cNsp lam' muLo' muHi' →
          edHourlyDualObj D pMin pMax lam' muLo' muHi' ≤
            edHourlyDualObj D pMin pMax lam muLo muHi := .rfl
lemma IsEdHourlyDualOptimal.isEdHourlyDualFeasible
    (h : IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi) :
    IsEdHourlyDualFeasible C cNsp lam muLo muHi := h.1
lemma IsEdHourlyDualOptimal.le_dualObj
    (h : IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi) {lam' : ℝ}
    {muLo' muHi' : G → ℝ} (h' : IsEdHourlyDualFeasible C cNsp lam' muLo' muHi') :
    edHourlyDualObj D pMin pMax lam' muLo' muHi' ≤ edHourlyDualObj D pMin pMax lam muLo muHi :=
  h.2 lam' muLo' muHi' h'
end

section DualWeakAndCS
variable [Fintype G]

/-- Exact duality-gap identity for the single-hour Economic Dispatch LP. -/
theorem edHourlyObj_sub_dualObj_eq {C : G → ℝ} {cNsp D : ℝ} {pMin pMax p : G → ℝ} {nsp : ℝ}
    {lam : ℝ} {muLo muHi : G → ℝ} (hp : IsEdHourlyFeasible D pMin pMax p nsp)
    (hd : IsEdHourlyDualFeasible C cNsp lam muLo muHi) :
    edHourlyObj C cNsp p nsp - edHourlyDualObj D pMin pMax lam muLo muHi =
      (cNsp - lam) * nsp + ∑ g, (muLo g * (p g - pMin g) + muHi g * (pMax g - p g)) := by
  have hC : ∑ g, C g * p g = ∑ g, (lam * p g + muLo g * p g - muHi g * p g) :=
    Finset.sum_congr rfl fun g _ ↦ by rw [← hd.stationarity_eq g]; ring
  rw [edHourlyObj_def, edHourlyDualObj_def, ← hp.balance_eq, hC]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_sub]
  ring

/-- **Weak duality** for the single-hour Economic Dispatch LP. -/
theorem edHourly_weak_duality {C : G → ℝ} {cNsp D : ℝ} {pMin pMax p : G → ℝ} {nsp : ℝ}
    {lam : ℝ} {muLo muHi : G → ℝ} (hp : IsEdHourlyFeasible D pMin pMax p nsp)
    (hd : IsEdHourlyDualFeasible C cNsp lam muLo muHi) :
    edHourlyDualObj D pMin pMax lam muLo muHi ≤ edHourlyObj C cNsp p nsp := by
  rw [← sub_nonneg, edHourlyObj_sub_dualObj_eq hp hd]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd.lam_le_cNsp) hp.nsp_nonneg)
    (Finset.sum_nonneg fun g _ ↦ add_nonneg
      (mul_nonneg (hd.muLo_nonneg g) (sub_nonneg.mpr (hp.lower_le g)))
      (mul_nonneg (hd.muHi_nonneg g) (sub_nonneg.mpr (hp.le_upper g))))

/-- **Complementary slackness** characterization of zero duality gap for single-hour ED. -/
theorem edHourly_complementary_slackness_iff {C : G → ℝ} {cNsp D : ℝ} {pMin pMax p : G → ℝ}
    {nsp : ℝ} {lam : ℝ} {muLo muHi : G → ℝ} (hp : IsEdHourlyFeasible D pMin pMax p nsp)
    (hd : IsEdHourlyDualFeasible C cNsp lam muLo muHi) :
    edHourlyObj C cNsp p nsp = edHourlyDualObj D pMin pMax lam muLo muHi ↔
      (cNsp - lam) * nsp = 0 ∧
        (∀ g, muLo g * (p g - pMin g) = 0) ∧ (∀ g, muHi g * (pMax g - p g) = 0) := by
  have h1 : 0 ≤ (cNsp - lam) * nsp := mul_nonneg (sub_nonneg.mpr hd.lam_le_cNsp) hp.nsp_nonneg
  have h2 : ∀ g, 0 ≤ muLo g * (p g - pMin g) :=
    fun g ↦ mul_nonneg (hd.muLo_nonneg g) (sub_nonneg.mpr (hp.lower_le g))
  have h3 : ∀ g, 0 ≤ muHi g * (pMax g - p g) :=
    fun g ↦ mul_nonneg (hd.muHi_nonneg g) (sub_nonneg.mpr (hp.le_upper g))
  rw [← sub_eq_zero, edHourlyObj_sub_dualObj_eq hp hd,
    add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg fun g _ ↦ add_nonneg (h2 g) (h3 g)),
    Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ add_nonneg (h2 g) (h3 g)]
  simp only [Finset.mem_univ, forall_const]
  exact and_congr_right fun _ ↦ by simp_rw [add_eq_zero_iff_of_nonneg (h2 _) (h3 _), forall_and]

/-- Equal primal and dual feasible objectives certify single-hour primal optimality. -/
theorem isEdHourlyOptimal_of_eq_dualObj {C : G → ℝ} {cNsp D : ℝ} {pMin pMax p : G → ℝ}
    {nsp : ℝ} {lam : ℝ} {muLo muHi : G → ℝ} (hp : IsEdHourlyFeasible D pMin pMax p nsp)
    (hd : IsEdHourlyDualFeasible C cNsp lam muLo muHi)
    (hEq : edHourlyObj C cNsp p nsp = edHourlyDualObj D pMin pMax lam muLo muHi) :
    IsEdHourlyOptimal C cNsp D pMin pMax p nsp :=
  ⟨hp, fun _ _ hp' ↦ hEq.trans_le (edHourly_weak_duality hp' hd)⟩

/-- Equal primal and dual feasible objectives certify single-hour dual optimality. -/
theorem isEdHourlyDualOptimal_of_eq_primalObj {C : G → ℝ} {cNsp D : ℝ} {pMin pMax p : G → ℝ}
    {nsp : ℝ} {lam : ℝ} {muLo muHi : G → ℝ} (hp : IsEdHourlyFeasible D pMin pMax p nsp)
    (hd : IsEdHourlyDualFeasible C cNsp lam muLo muHi)
    (hEq : edHourlyObj C cNsp p nsp = edHourlyDualObj D pMin pMax lam muLo muHi) :
    IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi :=
  ⟨hd, fun _ _ _ hd' ↦ (edHourly_weak_duality hp hd').trans_eq hEq⟩

end DualWeakAndCS

private def edHourlyToLpDual (lam : ℝ) (muHi : G → ℝ) : Unit ⊕ G → ℝ :=
  Sum.elim (fun _ ↦ lam) (fun g ↦ -muHi g)
private def edHourlyOfLpDual (C : G → ℝ) (y : Unit ⊕ G → ℝ) : ℝ × (G → ℝ) × (G → ℝ) :=
  (y (.inl ()), fun g ↦ C g - y (.inl ()) - y (.inr g), fun g ↦ -y (.inr g))

/-- The single-hour Economic Dispatch dual is unconditionally feasible for arbitrary `C`, `cNsp`. -/
theorem exists_edHourlyDualFeasible (C : G → ℝ) (cNsp : ℝ) :
    ∃ (lam : ℝ) (muLo muHi : G → ℝ), IsEdHourlyDualFeasible C cNsp lam muLo muHi := by
  refine ⟨cNsp, fun g ↦ max (C g - cNsp) 0, fun g ↦ max (cNsp - C g) 0,
    le_rfl, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun g ↦ ?_⟩
  dsimp only; rcases le_total cNsp (C g) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

section DualLpStrongDuality
variable [Fintype G]

private lemma edHourlyLpRhs_dotProduct_toLpDual (D : ℝ) (pMin pMax : G → ℝ)
    {C : G → ℝ} {lam : ℝ} {muLo muHi : G → ℝ} (hstat : ∀ g, lam + muLo g - muHi g = C g) :
    edHourlyLpRhs D pMin pMax ⬝ᵥ edHourlyToLpDual lam muHi + ∑ g, C g * pMin g =
      edHourlyDualObj D pMin pMax lam muLo muHi := by
  simp only [edHourlyLpRhs, edHourlyToLpDual, edHourlyDualObj, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ g, (pMax g - pMin g) * -muHi g = (∑ g, muHi g * pMin g) - ∑ g, muHi g * pMax g := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  have h2 : ∑ g, C g * pMin g =
      (∑ g, lam * pMin g) + (∑ g, muLo g * pMin g) - ∑ g, muHi g * pMin g := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [← hstat g]; ring
  rw [h1, h2, ← Finset.mul_sum]; ring

private lemma edHourlyLpRhs_dotProduct_ofLpDual (C : G → ℝ) (D : ℝ) (pMin pMax : G → ℝ)
    (y : Unit ⊕ G → ℝ) : edHourlyLpRhs D pMin pMax ⬝ᵥ y + ∑ g, C g * pMin g =
      edHourlyDualObj D pMin pMax (edHourlyOfLpDual C y).1 (edHourlyOfLpDual C y).2.1
        (edHourlyOfLpDual C y).2.2 := by
  have hstat : ∀ g, (edHourlyOfLpDual C y).1 + (edHourlyOfLpDual C y).2.1 g -
      (edHourlyOfLpDual C y).2.2 g = C g := fun g ↦ by simp only [edHourlyOfLpDual]; ring
  have hTo : edHourlyToLpDual (edHourlyOfLpDual C y).1 (edHourlyOfLpDual C y).2.2 = y := by
    ext r; rcases r with ⟨⟩ | g <;> simp [edHourlyToLpDual, edHourlyOfLpDual]
  rw [← edHourlyLpRhs_dotProduct_toLpDual D pMin pMax hstat, hTo]

private lemma isEdHourlyDualFeasible_iff_lpDualFeasible (C : G → ℝ) (cNsp lam : ℝ)
    (muLo muHi : G → ℝ) : IsEdHourlyDualFeasible C cNsp lam muLo muHi ↔
      LinearProgramming.IsDualFeasible (edHourlyLpMatrix G) (edHourlyLpCost C cNsp)
        (edHourlyToLpDual lam muHi) ∧ (∀ g, lam + muLo g - muHi g = C g) := by
  let _ := Classical.decEq G
  rw [isEdHourlyDualFeasible_iff, LinearProgramming.isDualFeasible_iff]
  have hm : ∀ (y : Unit ⊕ G → ℝ) (g : G),
      ((edHourlyLpMatrix G)ᵀ *ᵥ y) (.inl g) = y (.inl ()) + y (.inr g) ∧
      ((edHourlyLpMatrix G)ᵀ *ᵥ y) (.inr (.inl g)) = y (.inr g) := fun y g ↦ by
    simp [edHourlyLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, eq_comm]
  have hmr : ∀ y : Unit ⊕ G → ℝ, ((edHourlyLpMatrix G)ᵀ *ᵥ y) (.inr (.inr ())) = y (.inl ()) :=
    fun y ↦ by simp [edHourlyLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨fun ⟨hlam, hlo, hhi, hstat⟩ ↦ ⟨fun j ↦ ?_, hstat⟩, fun ⟨hlp, hstat⟩ ↦ ⟨?_, ?_, ?_, hstat⟩⟩
  · rcases j with g | (g | ⟨⟩)
    · rw [(hm _ g).1]; simp only [edHourlyLpCost, edHourlyToLpDual, Sum.elim_inl, Sum.elim_inr]
      linarith [hlo g, hstat g]
    · rw [(hm _ g).2]; simp only [edHourlyLpCost, edHourlyToLpDual, Sum.elim_inr, Sum.elim_inl]
      linarith [hhi g]
    · rw [hmr]; simpa [edHourlyLpCost, edHourlyToLpDual] using hlam
  · simpa [hmr, edHourlyToLpDual, edHourlyLpCost] using hlp (.inr (.inr ()))
  · intro g; have h1 := hlp (.inl g); rw [(hm _ g).1] at h1
    simp only [edHourlyLpCost, edHourlyToLpDual, Sum.elim_inl, Sum.elim_inr] at h1
    linarith [hstat g]
  · intro g; have h2 := hlp (.inr (.inl g)); rw [(hm _ g).2] at h2
    simp only [edHourlyLpCost, edHourlyToLpDual, Sum.elim_inr, Sum.elim_inl] at h2; linarith

private lemma isEdHourlyDualOptimal_ofLpDual {C : G → ℝ} {cNsp D : ℝ}
    {pMin pMax : G → ℝ} {y : Unit ⊕ G → ℝ}
    (hy : LinearProgramming.IsDualOptimal (edHourlyLpMatrix G) (edHourlyLpRhs D pMin pMax)
      (edHourlyLpCost C cNsp) y) :
    IsEdHourlyDualOptimal C cNsp D pMin pMax (edHourlyOfLpDual C y).1 (edHourlyOfLpDual C y).2.1
      (edHourlyOfLpDual C y).2.2 := by
  have hTo : edHourlyToLpDual (edHourlyOfLpDual C y).1 (edHourlyOfLpDual C y).2.2 = y := by
    ext r; rcases r with ⟨⟩ | g <;> simp [edHourlyToLpDual, edHourlyOfLpDual]
  refine ⟨(isEdHourlyDualFeasible_iff_lpDualFeasible C cNsp _ _ _).mpr
      ⟨hTo.symm ▸ hy.isDualFeasible, fun g ↦ by simp only [edHourlyOfLpDual]; ring⟩,
    fun lam' muLo' muHi' hd' ↦ ?_⟩
  rw [isEdHourlyDualFeasible_iff_lpDualFeasible] at hd'
  linarith [hy.dotProduct_le hd'.1, edHourlyLpRhs_dotProduct_toLpDual D pMin pMax hd'.2,
    edHourlyLpRhs_dotProduct_ofLpDual C D pMin pMax y]

/-- **Strong LP duality (primal optimal to dual optimal)** for single-hour Economic Dispatch. -/
theorem exists_edHourlyDualOptimal_of_isEdHourlyOptimal {C : G → ℝ} {cNsp D : ℝ}
    {pMin pMax p : G → ℝ} {nsp : ℝ} (hp : IsEdHourlyOptimal C cNsp D pMin pMax p nsp) :
    ∃ (lam : ℝ) (muLo muHi : G → ℝ),
      IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi ∧
        edHourlyDualObj D pMin pMax lam muLo muHi = edHourlyObj C cNsp p nsp := by
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal
    ((isEdHourlyOptimal_iff_lpPrimalOptimal C cNsp D pMin pMax p nsp).mp hp)
  have hto : edHourlyLpCost C cNsp ⬝ᵥ edHourlyToLpPrimal pMin pMax p nsp + ∑ g, C g * pMin g =
      edHourlyObj C cNsp p nsp := by
    simpa [edHourlyOfLpPrimal, edHourlyToLpPrimal] using
      edHourlyLpCost_dotProduct_eq C cNsp pMin (edHourlyToLpPrimal pMin pMax p nsp)
  refine ⟨_, _, _, isEdHourlyDualOptimal_ofLpDual hy, ?_⟩
  rw [← edHourlyLpRhs_dotProduct_ofLpDual C D pMin pMax y, ← hto, hEq]

/-- **Unconditional primal-dual attainment** for single-hour Economic Dispatch from feasibility. -/
theorem exists_edHourlyOptimal_and_dualOptimal_of_feasible {C : G → ℝ} {cNsp D : ℝ}
    {pMin pMax : G → ℝ} (hfeas : ∃ p₀ nsp₀, IsEdHourlyFeasible D pMin pMax p₀ nsp₀) :
    ∃ (p : G → ℝ) (nsp lam : ℝ) (muLo muHi : G → ℝ),
      IsEdHourlyOptimal C cNsp D pMin pMax p nsp ∧
        IsEdHourlyDualOptimal C cNsp D pMin pMax lam muLo muHi ∧
        edHourlyObj C cNsp p nsp = edHourlyDualObj D pMin pMax lam muLo muHi := by
  obtain ⟨p₀, nsp₀, hp₀⟩ := hfeas
  obtain ⟨lam₀, muLo₀, muHi₀, hd₀⟩ := exists_edHourlyDualFeasible C cNsp
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨_, (isEdHourlyFeasible_iff_lpPrimalFeasible D pMin pMax p₀ nsp₀).mp hp₀⟩
      ⟨_, ((isEdHourlyDualFeasible_iff_lpDualFeasible C cNsp lam₀ muLo₀ muHi₀).mp hd₀).1⟩
  refine ⟨_, _, _, _, _,
    (isEdHourlyOptimal_iff_lpPrimalOptimal C cNsp D pMin pMax _ _).mpr
      ((isEdHourlyFeasible_ofLpPrimal hx.isPrimalFeasible).2.symm ▸ hx),
    isEdHourlyDualOptimal_ofLpDual hy, ?_⟩
  rw [← edHourlyLpCost_dotProduct_eq C cNsp pMin x,
    ← edHourlyLpRhs_dotProduct_ofLpDual C D pMin pMax y, hEq]

end DualLpStrongDuality
end HourlyLpBridge

end Papers.arxiv_2310_19369
