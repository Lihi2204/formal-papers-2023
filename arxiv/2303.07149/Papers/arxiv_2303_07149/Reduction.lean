module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants
public import PaperLib.NumberTheory.NumericalSemigroup.HilbertSeries
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Quotient

/-!
# Reduction of Numerical Semigroup Apéry Minima to Representation Optimization

This module formalizes Section 2 of Feihu Liu and Guoce Xin,
*A Combinatorial Approach to Frobenius Numbers of Some Special Sequences* (`arXiv:2303.07149v1`),
building directly on `AddSubmonoid.aperyMin` and the numerical-semigroup invariant API in
`PaperLib.NumberTheory.NumericalSemigroup` together with Sylvester's denumerant
`Nat.denumerant` from `PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`.

Specifically, it develops:
- `Papers.arxiv_2303_07149.mem_closure_range_iff` and finite-card, positivity, and zero APIs
  for `Nat.denumerant`;
- the nonnegative and signed minimum-coordinate-sum optimization problems
  `Papers.arxiv_2303_07149.optRepCount` and `Papers.arxiv_2303_07149.optIntRepCount` with
  `IsLeast` and non-feasibility APIs;
- the denumerant bridge `Papers.arxiv_2303_07149.aperyMin_closure_insert_eq_sInf_denumerant`
  and the Frobenius, Sylvester-number, Sylvester-sum, and Bernoulli power-sum formulas in terms
  of denumerant minima;
- coprime residue-image permutation (`Papers.arxiv_2303_07149.image_aperyMin_mul_eq`), the
  shift-reduction theorems (`Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_shift`,
  `Papers.arxiv_2303_07149.aperyMin_closure_insert_shift_eq_sInf`), downstream monotonicity
  evaluation helpers (`Papers.arxiv_2303_07149.aperyMin_shift_eq_base`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_base_of_monotone`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_step_one`), signed-`B` reduction and comparison
  helpers (`Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_intShift`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_cast_eq_min`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_eq_min`), Shockley generator scaling
  (`Papers.arxiv_2303_07149.aperyMin_closure_insert_mul`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_insert_mul`), and monotonicity of linear,
  floor, and ceiling multiples (`Papers.arxiv_2303_07149.monotone_mul_div`,
  `Papers.arxiv_2303_07149.monotone_floor_mul_div`,
  `Papers.arxiv_2303_07149.monotone_ceil_mul_div`).

## Main declarations

- `Papers.arxiv_2303_07149.mem_closure_range_iff`,
  `Papers.arxiv_2303_07149.denumerant_eq_finset_card`,
  `Papers.arxiv_2303_07149.denumerant_pos_iff`,
  `Papers.arxiv_2303_07149.denumerant_eq_zero_of_notMem`,
  `Papers.arxiv_2303_07149.denumerant_eq_zero_iff`,
  `Papers.arxiv_2303_07149.denumerant_zero`: generator-combination characterization and
  `Nat.denumerant` bridge lemmas.
- `Papers.arxiv_2303_07149.optRepCount`, `Papers.arxiv_2303_07149.optRepCount_def`,
  `Papers.arxiv_2303_07149.optRepCount_le`, `Papers.arxiv_2303_07149.isLeast_optRepCount`,
  `Papers.arxiv_2303_07149.optRepCount_eq_iff`,
  `Papers.arxiv_2303_07149.exists_optRepCount_eq`, `Papers.arxiv_2303_07149.optRepCount_zero`,
  `Papers.arxiv_2303_07149.optRepCount_of_notMem`: optimization problem `O_B(M)` over
  nonnegative tuples.
- `Papers.arxiv_2303_07149.optIntRepCount`, `Papers.arxiv_2303_07149.optIntRepCount_def`,
  `Papers.arxiv_2303_07149.optIntRepCount_le`,
  `Papers.arxiv_2303_07149.isLeast_optIntRepCount`,
  `Papers.arxiv_2303_07149.optIntRepCount_eq_iff`,
  `Papers.arxiv_2303_07149.exists_optIntRepCount_eq`,
  `Papers.arxiv_2303_07149.optIntRepCount_zero`,
  `Papers.arxiv_2303_07149.optIntRepCount_of_not_exists`: signed optimization problem `O_B(M)`
  over integer tuples `b : Fin k → ℤ` with nonnegative counts.
- `Papers.arxiv_2303_07149.aperyMin_closure_insert_eq_sInf_denumerant`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_insert_eq_sup`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_insert_eq_sum`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_insert_eq_sum`,
  `Papers.arxiv_2303_07149.gapPowerSum_closure_insert_eq_sum_bernoulli`: denumerant bridge and
  invariant formulas.
- `Papers.arxiv_2303_07149.image_aperyMin_mul_eq`: coprime scaling invariance of the Apéry
  residue image.
- `Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_shift`,
  `Papers.arxiv_2303_07149.aperyMin_closure_insert_shift_eq_sInf`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_base`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_base_of_monotone`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_step_one`,
  `Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_intShift`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_cast_eq_min`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_eq_min`: reduction of shifted generators
  `(a, h*a + d*b_1, ..., h*a + d*b_k)` and signed-`B` variants.
- `Papers.arxiv_2303_07149.aperyMin_closure_insert_mul`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_insert_mul`: Shockley scaling formulas.
- `Papers.arxiv_2303_07149.monotone_mul_div`,
  `Papers.arxiv_2303_07149.monotone_floor_mul_div`,
  `Papers.arxiv_2303_07149.monotone_ceil_mul_div`: monotonicity of `a * x / b`, `⌊a * x / b⌋`,
  and `⌈a * x / b⌉` for `0 < a / b`.
- `Papers.arxiv_2303_07149.denumerant_witness`,
  `Papers.arxiv_2303_07149.denumerant_unrepresentable_witness`,
  `Papers.arxiv_2303_07149.shift_intShift_shockley_witness`: concrete verification witnesses.

## Source correspondence

Source file: `main.tex` (Section 2, lines 126–274; signed-`B`
application at lines 702–735).

- Section 1–2 setup (`d(a_0; A)`, representability):
  `Papers.arxiv_2303_07149.mem_closure_range_iff`, `Nat.denumerant`,
  `Papers.arxiv_2303_07149.denumerant_eq_finset_card`,
  `Papers.arxiv_2303_07149.denumerant_pos_iff`,
  `Papers.arxiv_2303_07149.denumerant_eq_zero_of_notMem`,
  `Papers.arxiv_2303_07149.denumerant_eq_zero_iff`,
  `Papers.arxiv_2303_07149.denumerant_zero`.
- `\label{LiuXin001}`: `Papers.arxiv_2303_07149.aperyMin_closure_insert_eq_sInf_denumerant`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_insert_eq_sup`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_insert_eq_sum`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_insert_eq_sum`,
  `Papers.arxiv_2303_07149.gapPowerSum_closure_insert_eq_sum_bernoulli`.
- `\label{0201}`: `Papers.arxiv_2303_07149.image_aperyMin_mul_eq` (together
  with `AddSubmonoid.sum_aperyMin_mul` and `AddSubmonoid.sup_aperyMin_mul` from
  `PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants`).
- Optimization problem `O_B(M)` and `\label{0202}`:
  `Papers.arxiv_2303_07149.optRepCount`, `Papers.arxiv_2303_07149.optIntRepCount`,
  `Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_shift`,
  `Papers.arxiv_2303_07149.aperyMin_closure_insert_shift_eq_sInf`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_base`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_base_of_monotone`,
  `Papers.arxiv_2303_07149.aperyMin_shift_eq_step_one`,
  `Papers.arxiv_2303_07149.isLeast_aperyMin_closure_insert_intShift`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_cast_eq_min`,
  `Papers.arxiv_2303_07149.aperyMin_intShift_eq_min`.
- `\label{adb12kg}`: `Papers.arxiv_2303_07149.aperyMin_closure_insert_mul`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_insert_mul`.
- Section 2 monotonicity proposition (lines 272–274):
  `Papers.arxiv_2303_07149.monotone_mul_div`,
  `Papers.arxiv_2303_07149.monotone_floor_mul_div`,
  `Papers.arxiv_2303_07149.monotone_ceil_mul_div`.

Note on generality: `\label{LiuXin001}` power sums hold for all `μ : ℕ` (generalizing `1 ≤ μ`),
and `\label{0202}` and `\label{adb12kg}` hold without requiring `0 < d` once `a.Coprime d` or
`Nat.setGcd ... = 1` is assumed.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_07149

open AddSubmonoid

section DenumerantAndOptimization

/-- Membership in `AddSubmonoid.closure (Set.range b)` is equivalent to representability as a
nonnegative integer linear combination `∑ i, b i * x i = m`. -/
theorem mem_closure_range_iff {k : ℕ} {b : Fin k → ℕ} {m : ℕ} :
    m ∈ AddSubmonoid.closure (Set.range b) ↔ ∃ x : Fin k → ℕ, ∑ i, b i * x i = m := by
  constructor
  · intro hm
    induction hm using closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨Pi.single i 1, ?_⟩
      simp [Pi.single_apply]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨x, hx⟩ := ihu
      obtain ⟨y, hy⟩ := ihv
      refine ⟨x + y, ?_⟩
      simp [mul_add, Finset.sum_add_distrib, hx, hy]
  · rintro ⟨x, rfl⟩
    refine Finset.sum_induction (fun i ↦ b i * x i) (· ∈ AddSubmonoid.closure (Set.range b))
      (fun _ _ ha hb ↦ add_mem ha hb) (zero_mem _) fun i _ ↦ ?_
    have hi : x i • b i ∈ AddSubmonoid.closure (Set.range b) :=
      nsmul_mem (subset_closure (Set.mem_range_self i)) (x i)
    simpa [smul_eq_mul, mul_comm] using hi

/-- When every generator `b i` is positive, `Nat.denumerant b (a₀ : ℤ)` equals the finite filtered
count of `x : Fin k → Fin (a₀ + 1)` solving `∑ i, b i * (x i : ℕ) = a₀`. -/
theorem denumerant_eq_finset_card {k : ℕ} (a₀ : ℕ) {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    Nat.denumerant b (a₀ : ℤ) =
      (Finset.univ.filter fun x : Fin k → Fin (a₀ + 1) ↦ ∑ i, b i * (x i : ℕ) = a₀).card := by
  classical
  let S₀ : Set (Fin k → ℕ) := Nat.coinRepSet b (a₀ : ℤ)
  let S₁ : Set (Fin k → Fin (a₀ + 1)) :=
    {x : Fin k → Fin (a₀ + 1) | ∑ i, b i * (x i : ℕ) = a₀}
  have hle : ∀ x ∈ S₀, ∀ i, x i < a₀ + 1 := by
    intro x hx i
    have hx_nat : ∑ j, b j * x j = a₀ := by
      rw [Nat.mem_coinRepSet_iff] at hx
      exact_mod_cast hx
    have hsingle : b i * x i ≤ ∑ j, b j * x j :=
      Finset.single_le_sum (f := fun j ↦ b j * x j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hxi : x i ≤ b i * x i := Nat.le_mul_of_pos_left (x i) (hb i)
    omega
  let e : S₀ ≃ S₁ :=
    { toFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, hle x.1 x.2 i⟩, by
        have hx := x.2
        rw [Nat.mem_coinRepSet_iff] at hx
        exact_mod_cast hx⟩
      invFun := fun y ↦ ⟨fun i ↦ (y.1 i : ℕ), by
        rw [Nat.mem_coinRepSet_iff]
        exact_mod_cast y.2⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun y ↦ by ext i; rfl }
  rw [Nat.denumerant_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

/-- For positive generators `b`, `0 < Nat.denumerant b (a₀ : ℤ)` if and only if
`a₀ ∈ AddSubmonoid.closure (Set.range b)`. -/
theorem denumerant_pos_iff {k : ℕ} {a₀ : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    0 < Nat.denumerant b (a₀ : ℤ) ↔ a₀ ∈ AddSubmonoid.closure (Set.range b) :=
  (Nat.mem_coinRepresentableSet_iff_pos_denumerant hb).symm.trans
    Nat.natCast_mem_coinRepresentableSet_iff_mem_closure

/-- If `a₀ ∉ AddSubmonoid.closure (Set.range b)`, then `Nat.denumerant b (a₀ : ℤ) = 0`. -/
theorem denumerant_eq_zero_of_notMem {k : ℕ} {a₀ : ℕ} {b : Fin k → ℕ}
    (ha₀ : a₀ ∉ AddSubmonoid.closure (Set.range b)) :
    Nat.denumerant b (a₀ : ℤ) = 0 := by
  have hemp : Nat.coinRepSet b (a₀ : ℤ) = ∅ := by
    ext x
    simp only [Nat.mem_coinRepSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx_nat : ∑ i, b i * x i = a₀ := by exact_mod_cast hx
    exact ha₀ (mem_closure_range_iff.mpr ⟨x, hx_nat⟩)
  rw [Nat.denumerant_def, hemp, Set.ncard_empty]

/-- For positive generators `b`, `Nat.denumerant b (a₀ : ℤ) = 0` if and only if
`a₀ ∉ AddSubmonoid.closure (Set.range b)`. -/
theorem denumerant_eq_zero_iff {k : ℕ} {a₀ : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    Nat.denumerant b (a₀ : ℤ) = 0 ↔ a₀ ∉ AddSubmonoid.closure (Set.range b) := by
  simpa [Nat.pos_iff_ne_zero] using (denumerant_pos_iff hb).not

/-- For positive generators `b`, `0` has unique representation `x = 0`, so
`Nat.denumerant b 0 = 1`. -/
theorem denumerant_zero {k : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    Nat.denumerant b 0 = 1 :=
  Nat.denumerant_zero hb

/-- Minimum total coordinate sum `O_B(M) = min {∑ i, x i | ∑ i, b i * x i = M}` over
`x : Fin k → ℕ`, defaulting to `0` via `sInf ∅` when
`M ∉ AddSubmonoid.closure (Set.range b)`. -/
@[expose] noncomputable def optRepCount {k : ℕ} (b : Fin k → ℕ) (M : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = c}

/-- Definitional unfolding of `Papers.arxiv_2303_07149.optRepCount`. -/
theorem optRepCount_def {k : ℕ} (b : Fin k → ℕ) (M : ℕ) :
    optRepCount b M = sInf {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = c} := rfl

/-- Any representation `∑ i, b i * x i = M` bounds `optRepCount b M` from above by `∑ i, x i`. -/
theorem optRepCount_le {k : ℕ} {b : Fin k → ℕ} {M : ℕ} {x : Fin k → ℕ}
    (hx : ∑ i, b i * x i = M) :
    optRepCount b M ≤ ∑ i, x i :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- When `M ∈ AddSubmonoid.closure (Set.range b)`, `optRepCount b M` is the least representation
size `∑ i, x i` achieving `∑ i, b i * x i = M`. -/
theorem isLeast_optRepCount {k : ℕ} {b : Fin k → ℕ} {M : ℕ}
    (hM : M ∈ AddSubmonoid.closure (Set.range b)) :
    IsLeast {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = c} (optRepCount b M) := by
  obtain ⟨x, hx⟩ := mem_closure_range_iff.mp hM
  exact ⟨Nat.sInf_mem ⟨∑ i, x i, x, hx, rfl⟩, fun _ hc ↦ Nat.sInf_le hc⟩

/-- Characterization of `optRepCount b M = c` via `IsLeast` when
`M ∈ AddSubmonoid.closure (Set.range b)`. -/
theorem optRepCount_eq_iff {k : ℕ} {b : Fin k → ℕ} {M : ℕ}
    (hM : M ∈ AddSubmonoid.closure (Set.range b)) (c : ℕ) :
    optRepCount b M = c ↔
      IsLeast {c' : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = c'} c :=
  ⟨fun h ↦ h ▸ isLeast_optRepCount hM, fun h ↦ (isLeast_optRepCount hM).unique h⟩

/-- When `M ∈ AddSubmonoid.closure (Set.range b)`, there exists `x : Fin k → ℕ` achieving
`optRepCount b M`. -/
theorem exists_optRepCount_eq {k : ℕ} {b : Fin k → ℕ} {M : ℕ}
    (hM : M ∈ AddSubmonoid.closure (Set.range b)) :
    ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = optRepCount b M :=
  (isLeast_optRepCount hM).1

/-- For `M = 0`, `optRepCount b 0 = 0`. -/
@[simp, grind =]
theorem optRepCount_zero {k : ℕ} (b : Fin k → ℕ) : optRepCount b 0 = 0 :=
  le_antisymm ((optRepCount_le (x := (0 : Fin k → ℕ)) (M := 0) (by simp)).trans (by simp))
    (Nat.zero_le _)

/-- When `M ∉ AddSubmonoid.closure (Set.range b)`, `optRepCount b M` defaults to `0`. -/
theorem optRepCount_of_notMem {k : ℕ} (b : Fin k → ℕ) {M : ℕ}
    (hM : M ∉ AddSubmonoid.closure (Set.range b)) :
    optRepCount b M = 0 := by
  have hemp : {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * x i = M ∧ ∑ i, x i = c} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx _
    exact hM (mem_closure_range_iff.mpr ⟨x, hx⟩)
  rw [optRepCount_def, hemp, Nat.sInf_empty]

/-- Signed minimum total coordinate sum
`O_B(M) = min {∑ i, x i | ∑ i, b i * (x i : ℤ) = M}` over `x : Fin k → ℕ` for integer vectors
`b : Fin k → ℤ` and `M : ℤ`, defaulting to `0` via `sInf ∅` when `M` is infeasible. -/
@[expose] noncomputable def optIntRepCount {k : ℕ} (b : Fin k → ℤ) (M : ℤ) : ℕ :=
  sInf {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = c}

/-- Definitional unfolding of `Papers.arxiv_2303_07149.optIntRepCount`. -/
theorem optIntRepCount_def {k : ℕ} (b : Fin k → ℤ) (M : ℤ) :
    optIntRepCount b M =
      sInf {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = c} := rfl

/-- Any nonnegative representation `∑ i, b i * (x i : ℤ) = M` bounds `optIntRepCount b M` from
above by `∑ i, x i`. -/
theorem optIntRepCount_le {k : ℕ} {b : Fin k → ℤ} {M : ℤ} {x : Fin k → ℕ}
    (hx : ∑ i, b i * (x i : ℤ) = M) :
    optIntRepCount b M ≤ ∑ i, x i :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- When `M : ℤ` is representable by `b : Fin k → ℤ` with nonnegative coefficients,
`optIntRepCount b M` is the least representation size `∑ i, x i`. -/
theorem isLeast_optIntRepCount {k : ℕ} {b : Fin k → ℤ} {M : ℤ}
    (hM : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M) :
    IsLeast {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = c}
      (optIntRepCount b M) := by
  obtain ⟨x, hx⟩ := hM
  exact ⟨Nat.sInf_mem ⟨∑ i, x i, x, hx, rfl⟩, fun _ hc ↦ Nat.sInf_le hc⟩

/-- Characterization of `optIntRepCount b M = c` via `IsLeast` when `M` is representable. -/
theorem optIntRepCount_eq_iff {k : ℕ} {b : Fin k → ℤ} {M : ℤ}
    (hM : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M) (c : ℕ) :
    optIntRepCount b M = c ↔
      IsLeast {c' : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = c'} c :=
  ⟨fun h ↦ h ▸ isLeast_optIntRepCount hM, fun h ↦ (isLeast_optIntRepCount hM).unique h⟩

/-- When `M : ℤ` is representable by `b : Fin k → ℤ`, there exists `x : Fin k → ℕ` achieving
`optIntRepCount b M`. -/
theorem exists_optIntRepCount_eq {k : ℕ} {b : Fin k → ℤ} {M : ℤ}
    (hM : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M) :
    ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = optIntRepCount b M :=
  (isLeast_optIntRepCount hM).1

/-- For `M = 0`, `optIntRepCount b 0 = 0`. -/
@[simp, grind =]
theorem optIntRepCount_zero {k : ℕ} (b : Fin k → ℤ) : optIntRepCount b 0 = 0 :=
  le_antisymm ((optIntRepCount_le (x := (0 : Fin k → ℕ)) (M := (0 : ℤ)) (by simp)).trans (by simp))
    (Nat.zero_le _)

/-- When `M : ℤ` is not representable by `b : Fin k → ℤ`, `optIntRepCount b M` defaults to `0`.
-/
theorem optIntRepCount_of_not_exists {k : ℕ} (b : Fin k → ℤ) {M : ℤ}
    (hM : ¬ ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M) :
    optIntRepCount b M = 0 := by
  have hemp : {c : ℕ | ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = M ∧ ∑ i, x i = c} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx _
    exact hM ⟨x, hx⟩
  rw [optIntRepCount_def, hemp, Nat.sInf_empty]

end DenumerantAndOptimization

section AperyInvariantsBridge

/-- Bridge between `(AddSubmonoid.closure (insert a (Set.range b))).aperyMin a r` and the minimal
denumerant-positive residue `N_r = sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)}`
when `0 < a`, every `b i` is positive, and `Nat.setGcd (insert a (Set.range b)) = 1`. -/
theorem aperyMin_closure_insert_eq_sInf_denumerant {k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hb : ∀ i, 0 < b i) (hgcd : Nat.setGcd (insert a (Set.range b)) = 1) (r : ℕ) :
    (AddSubmonoid.closure (insert a (Set.range b))).aperyMin a r =
      sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} := by
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hgcd
  rw [aperyMin_closure_insert_eq_sInf ha hS r]
  congr 1
  ext a₀
  simp only [Set.mem_ofPred_eq, denumerant_pos_iff hb, and_comm]

/-- Frobenius number of `AddSubmonoid.closure (insert a (Set.range b))` expressed via the
denumerant-positive residue minima `N_r`. -/
theorem numericalFrobenius_closure_insert_eq_sup {k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hb : ∀ i, 0 < b i) (hgcd : Nat.setGcd (insert a (Set.range b)) = 1) :
    (AddSubmonoid.closure (insert a (Set.range b))).numericalFrobenius =
      (((Finset.range a).sup
        (fun r ↦ sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)}) : ℕ) : ℤ) -
        (a : ℤ) := by
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hgcd
  have ha_mem : a ∈ AddSubmonoid.closure (insert a (Set.range b)) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha_mem ha]
  congr 2
  refine Finset.sup_congr rfl fun r _ ↦ ?_
  exact aperyMin_closure_insert_eq_sInf_denumerant ha hb hgcd r

/-- Sylvester number (genus) of `AddSubmonoid.closure (insert a (Set.range b))` expressed via the
denumerant-positive residue minima `N_r` over `Finset.Ico 1 a`. -/
theorem numericalGenus_closure_insert_eq_sum {k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hb : ∀ i, 0 < b i) (hgcd : Nat.setGcd (insert a (Set.range b)) = 1) :
    ((AddSubmonoid.closure (insert a (Set.range b))).numericalGenus : ℚ) =
      (∑ r ∈ Finset.Ico 1 a,
        ((sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} : ℕ) : ℚ)) / (a : ℚ) -
          ((a : ℚ) - 1) / 2 := by
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hgcd
  have ha_mem : a ∈ AddSubmonoid.closure (insert a (Set.range b)) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalGenus_eq_sum_Ico_aperyMin hS ha_mem ha]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [aperyMin_closure_insert_eq_sInf_denumerant ha hb hgcd r]

/-- Sylvester sum (`gapPowerSum 1`) of `AddSubmonoid.closure (insert a (Set.range b))` expressed via
the denumerant-positive residue minima `N_r` over `Finset.Ico 1 a`. -/
theorem gapPowerSum_one_closure_insert_eq_sum {k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hb : ∀ i, 0 < b i) (hgcd : Nat.setGcd (insert a (Set.range b)) = 1) :
    ((AddSubmonoid.closure (insert a (Set.range b))).gapPowerSum 1 : ℚ) =
      (∑ r ∈ Finset.Ico 1 a,
        ((sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} : ℕ) : ℚ) ^ 2) /
          (2 * (a : ℚ)) -
        (∑ r ∈ Finset.Ico 1 a,
          ((sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} : ℕ) : ℚ)) / 2 +
          ((a : ℚ) ^ 2 - 1) / 12 := by
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hgcd
  have ha_mem : a ∈ AddSubmonoid.closure (insert a (Set.range b)) :=
    subset_closure (Set.mem_insert a _)
  rw [gapPowerSum_one_eq_sum_Ico_aperyMin hS ha_mem ha]
  have hcongr : ∀ p : ℕ,
      ∑ r ∈ Finset.Ico 1 a, ((AddSubmonoid.closure (insert a (Set.range b))).aperyMin a r : ℚ) ^ p =
        ∑ r ∈ Finset.Ico 1 a,
          ((sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} : ℕ) : ℚ) ^ p :=
    fun p ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [aperyMin_closure_insert_eq_sInf_denumerant ha hb hgcd r]
  simpa only [pow_one] using
    congrArg₂ (fun x y ↦ x / (2 * (a : ℚ)) - y / 2 + ((a : ℚ) ^ 2 - 1) / 12) (hcongr 2) (hcongr 1)

/-- Sylvester power sum (`gapPowerSum μ`) of `AddSubmonoid.closure (insert a (Set.range b))`
expressed via Bernoulli numbers and the denumerant-positive residue minima `N_r` over
`Finset.Ico 1 a`. -/
theorem gapPowerSum_closure_insert_eq_sum_bernoulli {k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hb : ∀ i, 0 < b i) (hgcd : Nat.setGcd (insert a (Set.range b)) = 1) (μ : ℕ) :
    ((AddSubmonoid.closure (insert a (Set.range b))).gapPowerSum μ : ℚ) =
      ((μ + 1 : ℚ)⁻¹) * ∑ κ ∈ Finset.range (μ + 1),
        (((μ + 1).choose κ : ℚ) * bernoulli κ * (a : ℚ) ^ ((κ : ℤ) - 1) *
          ∑ r ∈ Finset.Ico 1 a,
            ((sInf {a₀ : ℕ | a₀ ≡ r [MOD a] ∧ 0 < Nat.denumerant b (a₀ : ℤ)} : ℕ) : ℚ) ^
              (μ + 1 - κ)) +
        bernoulli (μ + 1) / (μ + 1 : ℚ) * ((a : ℚ) ^ (μ + 1) - 1) := by
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hgcd
  have ha_mem : a ∈ AddSubmonoid.closure (insert a (Set.range b)) :=
    subset_closure (Set.mem_insert a _)
  rw [gapPowerSum_eq_sum_bernoulli_aperyMin hS ha_mem ha μ]
  congr 2
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [aperyMin_closure_insert_eq_sInf_denumerant ha hb hgcd r]

end AperyInvariantsBridge

section CoprimeResidueImage

private lemma image_mul_mod_range_eq {a d : ℕ} (ha : 0 < a) (had : a.Coprime d) :
    (Finset.range a).image (fun r ↦ (d * r) % a) = Finset.range a := by
  have hsub : (Finset.range a).image (fun r ↦ (d * r) % a) ⊆ Finset.range a := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
  have hinj : Set.InjOn (fun r ↦ (d * r) % a) (Finset.range a) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hmod : d * r₁ ≡ d * r₂ [MOD a] := heq
    exact (Nat.ModEq.cancel_left_of_coprime had hmod).eq_of_lt_of_lt hr₁ hr₂
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])

/-- Coprime scaling permutes the Apéry residue minima: for `0 < a` and `a.Coprime d`, the image of
`Finset.range a` under `r ↦ S.aperyMin a (d * r)` equals its image under `S.aperyMin a`. -/
theorem image_aperyMin_mul_eq (S : AddSubmonoid ℕ) {a d : ℕ} (ha : 0 < a) (had : a.Coprime d) :
    (Finset.range a).image (fun r ↦ S.aperyMin a (d * r)) =
      (Finset.range a).image (S.aperyMin a) := by
  calc
    (Finset.range a).image (fun r ↦ S.aperyMin a (d * r))
      = (Finset.range a).image (fun r ↦ S.aperyMin a ((d * r) % a)) := by
        refine Finset.image_congr fun r _ ↦ ?_
        rw [aperyMin_mod_eq]
    _ = ((Finset.range a).image (fun r ↦ (d * r) % a)).image (S.aperyMin a) := by
        rw [Finset.image_image]
        rfl
    _ = (Finset.range a).image (S.aperyMin a) := by
        rw [image_mul_mod_range_eq ha had]

end CoprimeResidueImage

section ShiftReduction

/-- `IsLeast` characterization of
`(AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r)`
via `optRepCount b (m * a + r)` over feasible `m : ℕ` (`m * a +
  r ∈ AddSubmonoid.closure (Set.range b)`). -/
theorem isLeast_aperyMin_closure_insert_shift {k a d h r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hr : r < a)
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1) :
    IsLeast
      {v : ℕ | ∃ m : ℕ, m * a + r ∈ AddSubmonoid.closure (Set.range b) ∧
        v = optRepCount b (m * a + r) * (h * a) + (m * a + r) * d}
      ((AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a +
        d * b i)))).aperyMin a (d * r)) := by
  let g : Fin k → ℕ := fun i ↦ h * a + d * b i
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (insert a (Set.range g))
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hmin := isLeast_aperyMin_closure_insert ha hS (d * r)
  have hdecomp : ∀ x : Fin k → ℕ,
      ∑ i, g i * x i = (∑ i, x i) * (h * a) + (∑ i, b i * x i) * d := fun x ↦ by
    have hsplit : ∑ i, g i * x i = ∑ i, x i * (h * a) + ∑ i, b i * x i * d := by
      simp only [g, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
  have hmod_iff : ∀ M : ℕ, d * M ≡ d * r [MOD a] ↔ ∃ m : ℕ, M = m * a + r := by
    intro M
    have hcancel : d * M ≡ d * r [MOD a] ↔ M ≡ r [MOD a] :=
      ⟨fun h ↦ Nat.ModEq.cancel_left_of_coprime had h, fun h ↦ h.mul_left d⟩
    rw [hcancel]
    constructor
    · intro hmod
      refine ⟨M / a, ?_⟩
      have hrem : M % a = r := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod
      have hdiv := Nat.div_add_mod M a
      rw [mul_comm a (M / a), hrem] at hdiv
      exact hdiv.symm
    · rintro ⟨m, rfl⟩
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  have hadd_mod : ∀ u v : ℕ, u * (h * a) + v ≡ v [MOD a] := fun u v ↦ by
    rw [Nat.ModEq, Nat.add_mod, ← mul_assoc, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  refine ⟨?_, ?_⟩
  · obtain ⟨hs_mem, hs_mod⟩ := hmin.1
    obtain ⟨x, hx⟩ := mem_closure_range_iff.mp hs_mem
    let M : ℕ := ∑ i, b i * x i
    have hM_mem : M ∈ AddSubmonoid.closure (Set.range b) := mem_closure_range_iff.mpr ⟨x, rfl⟩
    have hs_mod' : d * M ≡ d * r [MOD a] := by
      have h1 : ∑ i, g i * x i ≡ d * M [MOD a] := by
        rw [hdecomp, mul_comm M d]
        exact hadd_mod (∑ i, x i) (d * M)
      exact h1.symm.trans (hx.symm ▸ hs_mod)
    obtain ⟨m, hm⟩ := (hmod_iff M).mp hs_mod'
    have hm_mem : m * a + r ∈ AddSubmonoid.closure (Set.range b) := hm ▸ hM_mem
    obtain ⟨x₀, hx₀, hcnt⟩ := exists_optRepCount_eq hm_mem
    let s₀ : ℕ := ∑ i, g i * x₀ i
    have hs₀_mem : s₀ ∈ AddSubmonoid.closure (Set.range g) := mem_closure_range_iff.mpr ⟨x₀, rfl⟩
    have hs₀_eq : s₀ = optRepCount b (m * a + r) * (h * a) + (m * a + r) * d := by
      dsimp only [s₀]
      rw [hdecomp, hx₀, hcnt]
    have hs₀_mod : s₀ ≡ d * r [MOD a] := by
      rw [hs₀_eq, mul_comm (m * a + r) d]
      have hmul : d * (m * a + r) ≡ d * r [MOD a] := (hmod_iff (m * a + r)).mpr ⟨m, rfl⟩
      exact (hadd_mod (optRepCount b (m * a + r)) (d * (m * a + r))).trans hmul
    have hs_le : S.aperyMin a (d * r) ≤ s₀ := hmin.2 ⟨hs₀_mem, hs₀_mod⟩
    have hle_opt : optRepCount b (m * a + r) ≤ ∑ i, x i := optRepCount_le (hm ▸ rfl)
    have hs₀_le : s₀ ≤ S.aperyMin a (d * r) := by
      have h1 : optRepCount b (m * a + r) * (h * a) + (m * a + r) * d ≤
          (∑ i, x i) * (h * a) + M * d := by
        rw [← hm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right (h * a) (hm ▸ hle_opt)) (M * d)
      dsimp only [S]
      rw [hs₀_eq, ← hx, hdecomp]
      exact h1
    have h_eq : S.aperyMin a (d * r) = s₀ := le_antisymm hs_le hs₀_le
    exact ⟨m, hm_mem, h_eq.trans hs₀_eq⟩
  · rintro v ⟨m, hm_mem, rfl⟩
    obtain ⟨x, hx, hcnt⟩ := exists_optRepCount_eq hm_mem
    let s : ℕ := ∑ i, g i * x i
    have hs_mem : s ∈ AddSubmonoid.closure (Set.range g) := mem_closure_range_iff.mpr ⟨x, rfl⟩
    have hs_eq : s = optRepCount b (m * a + r) * (h * a) + (m * a + r) * d := by
      dsimp only [s]
      rw [hdecomp, hx, hcnt]
    have hs_mod : s ≡ d * r [MOD a] := by
      rw [hs_eq, mul_comm (m * a + r) d]
      have hmul : d * (m * a + r) ≡ d * r [MOD a] := (hmod_iff (m * a + r)).mpr ⟨m, rfl⟩
      exact (hadd_mod (optRepCount b (m * a + r)) (d * (m * a + r))).trans hmul
    exact hs_eq ▸ hmin.2 ⟨hs_mem, hs_mod⟩

/-- Reduction formula for
`(AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r)`
as an `sInf` over feasible nonnegative `m : ℕ`. -/
theorem aperyMin_closure_insert_shift_eq_sInf {k a d h r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hr : r < a)
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r) =
      sInf {v : ℕ | ∃ m : ℕ, m * a + r ∈ AddSubmonoid.closure (Set.range b) ∧
        v = optRepCount b (m * a + r) * (h * a) + (m * a + r) * d} :=
  (isLeast_aperyMin_closure_insert_shift ha had hr hgcd).csInf_eq.symm

/-- Downstream evaluation helper: when `r ∈ AddSubmonoid.closure (Set.range b)` and `m = 0` gives
the smallest objective value among all feasible `m : ℕ`, `S.aperyMin a (d * r)` equals the `m = 0`
value. -/
theorem aperyMin_shift_eq_base {k a d h r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hr : r < a)
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1)
    (hr_mem : r ∈ AddSubmonoid.closure (Set.range b))
    (hmin : ∀ m : ℕ, m * a + r ∈ AddSubmonoid.closure (Set.range b) →
      optRepCount b r * (h * a) + r * d ≤
        optRepCount b (m * a + r) * (h * a) + (m * a + r) * d) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r) =
      optRepCount b r * (h * a) + r * d := by
  have hleast := isLeast_aperyMin_closure_insert_shift ha had hr hgcd
  refine hleast.unique ⟨⟨0, by simpa using hr_mem, by simp⟩, ?_⟩
  rintro v ⟨m, hm_mem, rfl⟩
  exact hmin m hm_mem

/-- Monotone specialization of `Papers.arxiv_2303_07149.aperyMin_shift_eq_base`: when
`r ∈ AddSubmonoid.closure (Set.range b)` and
`m ↦ optRepCount b (m * a + r) * (h * a) + (m * a + r) * d` is monotone on `ℕ`,
`S.aperyMin a (d * r)` evaluates at `m = 0`. -/
theorem aperyMin_shift_eq_base_of_monotone {k a d h r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hr : r < a)
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1)
    (hr_mem : r ∈ AddSubmonoid.closure (Set.range b))
    (hmono : Monotone (fun m : ℕ ↦ optRepCount b (m * a + r) * (h * a) + (m * a + r) * d)) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r) =
      optRepCount b r * (h * a) + r * d :=
  aperyMin_shift_eq_base ha had hr hgcd hr_mem fun m _ ↦ by
    simpa using hmono (Nat.zero_le m)

/-- Downstream evaluation helper when `m = 0` is infeasible
(`r ∉ AddSubmonoid.closure (Set.range b)`), `a + r ∈ AddSubmonoid.closure (Set.range b)`, and
every feasible `m ≥ 1` has value at least the `m = 1` value: then `S.aperyMin a (d * r)` equals
the `m = 1` value. -/
theorem aperyMin_shift_eq_step_one {k a d h r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hr : r < a)
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1)
    (hr_not : r ∉ AddSubmonoid.closure (Set.range b))
    (har_mem : a + r ∈ AddSubmonoid.closure (Set.range b))
    (hmin : ∀ m : ℕ, 1 ≤ m → m * a + r ∈ AddSubmonoid.closure (Set.range b) →
      optRepCount b (a + r) * (h * a) + (a + r) * d ≤
        optRepCount b (m * a + r) * (h * a) + (m * a + r) * d) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r) =
      optRepCount b (a + r) * (h * a) + (a + r) * d := by
  have hleast := isLeast_aperyMin_closure_insert_shift ha had hr hgcd
  refine hleast.unique ⟨⟨1, by simpa using har_mem, by simp⟩, ?_⟩
  rintro v ⟨m, hm_mem, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [zero_mul, zero_add] at hm_mem
    exact absurd hm_mem hr_not
  · exact hmin m hm_pos hm_mem

/-- Signed-`B` version of shifted Apéry reduction: for integer shifts `b : Fin k → ℤ` and
nonnegative generators `g : Fin k → ℕ` satisfying `(g i : ℤ) = (h : ℤ) * a + d * b i`,
`((AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) : ℤ)` is the least element
of the set of feasible `ℤ`-indexed optimization values
`(optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d`. -/
theorem isLeast_aperyMin_closure_insert_intShift {k a d h : ℕ} {g : Fin k → ℕ}
    {b : Fin k → ℤ} (ha : 0 < a) (had : a.Coprime d)
    (hg : ∀ i, (g i : ℤ) = (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range g)) = 1) (r : ℕ) :
    IsLeast
      {v : ℤ | ∃ m : ℤ, (∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m * a + r) ∧
        v = (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d}
      ((AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) : ℤ) := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (insert a (Set.range g))
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hmin := isLeast_aperyMin_closure_insert ha hS (d * r)
  have hdecomp : ∀ x : Fin k → ℕ,
      ((∑ i, g i * x i : ℕ) : ℤ) =
        (∑ i, x i : ℤ) * ((h : ℤ) * a) + (∑ i, b i * (x i : ℤ)) * d := fun x ↦ by
    have hsplit : ((∑ i, g i * x i : ℕ) : ℤ) =
        (∑ i, (x i : ℤ) * ((h : ℤ) * a)) + (∑ i, b i * (x i : ℤ) * d) := by
      push_cast
      simp_rw [hg]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum]
  have hmod_z : ∀ (M : ℤ), (d : ℤ) * M ≡ (d : ℤ) * r [ZMOD (a : ℤ)] → ∃ m : ℤ, M = m * a + r := by
    intro M hmod
    have hcop_z : IsCoprime (a : ℤ) (d : ℤ) := by
      simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] using had.gcd_eq_one
    have hdvd_a : (a : ℤ) ∣ (d : ℤ) * (M - r) := by
      rw [mul_sub]
      exact Int.modEq_iff_dvd.mp hmod.symm
    have hdvd : (a : ℤ) ∣ M - r := hcop_z.dvd_of_dvd_mul_left hdvd_a
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    linarith
  have hcast_mod : ∀ (s : ℕ) (m : ℤ),
      (s : ℤ) = (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d →
      s ≡ d * r [MOD a] := by
    intro s m hs_eq
    rw [← Int.natCast_modEq_iff]
    rw [hs_eq]
    have h1 : (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d ≡
        (m * a + r) * d [ZMOD a] := by
      refine Int.modEq_iff_dvd.mpr ?_
      refine ⟨-((optIntRepCount b (m * a + r) : ℤ) * h), ?_⟩
      ring
    have h2 : (m * a + r) * d ≡ ((d * r : ℕ) : ℤ) [ZMOD a] := by
      refine Int.modEq_iff_dvd.mpr ?_
      refine ⟨-(m * d), ?_⟩
      push_cast
      ring
    exact h1.trans h2
  refine ⟨?_, ?_⟩
  · obtain ⟨hs_mem, hs_mod⟩ := hmin.1
    obtain ⟨x, hx⟩ := mem_closure_range_iff.mp hs_mem
    let M : ℤ := ∑ i, b i * (x i : ℤ)
    have hsum_cast : (S.aperyMin a (d * r) : ℤ) =
        (∑ i, x i : ℤ) * ((h : ℤ) * a) + M * d := by
      rw [← hx, hdecomp]
    have hmod_dm : (d : ℤ) * M ≡ (d : ℤ) * r [ZMOD (a : ℤ)] := by
      have hs_z : ((S.aperyMin a (d * r) : ℕ) : ℤ) ≡ ((d * r : ℕ) : ℤ) [ZMOD a] :=
        Int.natCast_modEq_iff.mpr hs_mod
      rw [hsum_cast] at hs_z
      have h1 : (d : ℤ) * M ≡ (∑ i, x i : ℤ) * ((h : ℤ) * a) + M * d [ZMOD a] := by
        refine Int.modEq_iff_dvd.mpr ?_
        refine ⟨(∑ i, x i : ℤ) * h, ?_⟩
        ring
      push_cast at hs_z
      exact h1.trans hs_z
    obtain ⟨m, hm⟩ := hmod_z M hmod_dm
    have hm_rep : ∃ y : Fin k → ℕ, ∑ i, b i * (y i : ℤ) = m * a + r := ⟨x, hm ▸ rfl⟩
    obtain ⟨x₀, hx₀, hcnt⟩ := exists_optIntRepCount_eq hm_rep
    let s₀ : ℕ := ∑ i, g i * x₀ i
    have hs₀_mem : s₀ ∈ AddSubmonoid.closure (Set.range g) := mem_closure_range_iff.mpr ⟨x₀, rfl⟩
    have hs₀_eq : (s₀ : ℤ) =
        (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d := by
      dsimp only [s₀]
      rw [hdecomp, hx₀, ← Nat.cast_sum, hcnt]
    have hs₀_mod : s₀ ≡ d * r [MOD a] := hcast_mod s₀ m hs₀_eq
    have hs_le : (S.aperyMin a (d * r) : ℤ) ≤ (s₀ : ℤ) :=
      Int.ofNat_le.mpr (hmin.2 ⟨hs₀_mem, hs₀_mod⟩)
    have hle_opt : optIntRepCount b (m * a + r) ≤ ∑ i, x i := optIntRepCount_le (hm ▸ rfl)
    have hs₀_le : (s₀ : ℤ) ≤ (S.aperyMin a (d * r) : ℤ) := by
      rw [hs₀_eq, hsum_cast, hm]
      have hopt_z : (optIntRepCount b (m * a + r) : ℤ) ≤ (∑ i, x i : ℤ) := by
        exact_mod_cast hle_opt
      have hha : (0 : ℤ) ≤ (h : ℤ) * a := by positivity
      linarith [mul_le_mul_of_nonneg_right hopt_z hha]
    exact ⟨m, hm_rep, (le_antisymm hs_le hs₀_le).trans hs₀_eq⟩
  · rintro v ⟨m, hm_rep, rfl⟩
    obtain ⟨x₀, hx₀, hcnt⟩ := exists_optIntRepCount_eq hm_rep
    let s₀ : ℕ := ∑ i, g i * x₀ i
    have hs₀_mem : s₀ ∈ AddSubmonoid.closure (Set.range g) := mem_closure_range_iff.mpr ⟨x₀, rfl⟩
    have hs₀_eq : (s₀ : ℤ) =
        (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d := by
      dsimp only [s₀]
      rw [hdecomp, hx₀, ← Nat.cast_sum, hcnt]
    have hs₀_mod : s₀ ≡ d * r [MOD a] := hcast_mod s₀ m hs₀_eq
    rw [← hs₀_eq]
    exact Int.ofNat_le.mpr (hmin.2 ⟨hs₀_mem, hs₀_mod⟩)

/-- Signed-`B` `ℤ`-valued comparison helper: when `m₀` minimizes the objective over `0 ≤ m` and
`m₁` minimizes the objective over `m < 0`,
`((AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) : ℤ)` equals `min (val m₀)
  (val m₁)`. -/
theorem aperyMin_intShift_cast_eq_min {k a d h r : ℕ} {g : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : 0 < a) (had : a.Coprime d)
    (hg : ∀ i, (g i : ℤ) = (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range g)) = 1)
    {m₀ m₁ : ℤ}
    (hm₀ : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m₀ * a + r)
    (hm₁ : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m₁ * a + r)
    (hnonneg : ∀ m : ℤ, 0 ≤ m → (∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m * a + r) →
      (optIntRepCount b (m₀ * a + r) : ℤ) * ((h : ℤ) * a) + (m₀ * a + r) * d ≤
        (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d)
    (hneg : ∀ m : ℤ, m < 0 → (∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m * a + r) →
      (optIntRepCount b (m₁ * a + r) : ℤ) * ((h : ℤ) * a) + (m₁ * a + r) * d ≤
        (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d) :
    ((AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) : ℤ) =
      min ((optIntRepCount b (m₀ * a + r) : ℤ) * ((h : ℤ) * a) + (m₀ * a + r) * d)
        ((optIntRepCount b (m₁ * a + r) : ℤ) * ((h : ℤ) * a) + (m₁ * a + r) * d) := by
  have hleast := isLeast_aperyMin_closure_insert_intShift ha had hg hgcd r
  let v₀ : ℤ := (optIntRepCount b (m₀ * a + r) : ℤ) * ((h : ℤ) * a) + (m₀ * a + r) * d
  let v₁ : ℤ := (optIntRepCount b (m₁ * a + r) : ℤ) * ((h : ℤ) * a) + (m₁ * a + r) * d
  refine hleast.unique ⟨?_, ?_⟩
  · rcases le_total v₀ v₁ with hle | hle
    · rw [min_eq_left hle]
      exact ⟨m₀, hm₀, rfl⟩
    · rw [min_eq_right hle]
      exact ⟨m₁, hm₁, rfl⟩
  · rintro v ⟨m, hm_rep, rfl⟩
    rcases le_or_gt 0 m with hm | hm
    · exact min_le_of_left_le (hnonneg m hm hm_rep)
    · exact min_le_of_right_le (hneg m hm hm_rep)

/-- Signed-`B` `ℕ`-valued evaluation helper: when `m₀` and `m₁` minimize the objective over
`0 ≤ m` and `m < 0` with nonnegative natural values `t₀` and `t₁`,
`(AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) = min t₀ t₁`. -/
theorem aperyMin_intShift_eq_min {k a d h r : ℕ} {g : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : 0 < a) (had : a.Coprime d)
    (hg : ∀ i, (g i : ℤ) = (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range g)) = 1)
    {m₀ m₁ : ℤ} {t₀ t₁ : ℕ}
    (hm₀ : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m₀ * a + r)
    (hm₁ : ∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m₁ * a + r)
    (ht₀ : (t₀ : ℤ) = (optIntRepCount b (m₀ * a + r) : ℤ) * ((h : ℤ) * a) + (m₀ * a + r) * d)
    (ht₁ : (t₁ : ℤ) = (optIntRepCount b (m₁ * a + r) : ℤ) * ((h : ℤ) * a) + (m₁ * a + r) * d)
    (hnonneg : ∀ m : ℤ, 0 ≤ m → (∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m * a + r) →
      (t₀ : ℤ) ≤ (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d)
    (hneg : ∀ m : ℤ, m < 0 → (∃ x : Fin k → ℕ, ∑ i, b i * (x i : ℤ) = m * a + r) →
      (t₁ : ℤ) ≤ (optIntRepCount b (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d) :
    (AddSubmonoid.closure (insert a (Set.range g))).aperyMin a (d * r) = min t₀ t₁ := by
  have hcast := aperyMin_intShift_cast_eq_min ha had hg hgcd hm₀ hm₁
    (fun m hm hm_rep ↦ ht₀ ▸ hnonneg m hm hm_rep)
    (fun m hm hm_rep ↦ ht₁ ▸ hneg m hm hm_rep)
  rw [← ht₀, ← ht₁, ← Nat.cast_min] at hcast
  exact Nat.cast_injective hcast

end ShiftReduction

section ShockleyScaling

private lemma coprime_of_setGcd_insert_mul {k a d : ℕ} {b : Fin k → ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1) :
    a.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one, ← hgcd]
  refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
  rcases hx with rfl | ⟨i, rfl⟩
  · exact Nat.gcd_dvd_left x d
  · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) (b i)

private lemma isNumericalSemigroup_closure_insert_of_mul {k a d : ℕ} {b : Fin k → ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup := by
  have had : a.Coprime d := coprime_of_setGcd_insert_mul hgcd
  have hS' : (AddSubmonoid.closure (insert a ((d * ·) '' Set.range b))).IsNumericalSemigroup := by
    rw [← Set.range_comp (d * ·) b]
    exact (isNumericalSemigroup_closure_iff _).mpr hgcd
  exact (isNumericalSemigroup_closure_insert_image_mul_iff had (Set.range b)).mp hS'

/-- Shockley scaling of Apéry residue minima: when
`Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1` and `0 < a`, scaling generators by `d`
scales the `d * r` residue minimum by `d`. -/
theorem aperyMin_closure_insert_mul {k a d : ℕ} (ha : 0 < a) {b : Fin k → ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1) (r : ℕ) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ d * b i)))).aperyMin a (d * r) =
      d * (AddSubmonoid.closure (insert a (Set.range b))).aperyMin a r := by
  have had : a.Coprime d := coprime_of_setGcd_insert_mul hgcd
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_insert_of_mul hgcd
  rw [show Set.range (fun i ↦ d * b i) = (d * ·) '' Set.range b from Set.range_comp (d * ·) b]
  exact aperyMin_closure_insert_image_mul ha had hS r

/-- Shockley's Frobenius scaling formula: when
`Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1`,
`g(a, db_1, ..., db_k) = d * g(a, b_1, ..., b_k) + (d - 1) * a`. -/
theorem numericalFrobenius_closure_insert_mul {k a d : ℕ} {b : Fin k → ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range (fun i ↦ d * b i))) = 1) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ d * b i)))).numericalFrobenius =
      (d : ℤ) * (AddSubmonoid.closure (insert a (Set.range b))).numericalFrobenius +
        ((d : ℤ) - 1) * (a : ℤ) := by
  have had : a.Coprime d := coprime_of_setGcd_insert_mul hgcd
  have hS : (AddSubmonoid.closure (insert a (Set.range b))).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_insert_of_mul hgcd
  rw [show Set.range (fun i ↦ d * b i) = (d * ·) '' Set.range b from Set.range_comp (d * ·) b]
  exact numericalFrobenius_closure_insert_image_mul had hS

end ShockleyScaling

section LinearFloorCeilMonotonicity

/-- If `0 < a / b` in a linearly ordered field, then `x ↦ a * x / b` is monotone. -/
theorem monotone_mul_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (hab : 0 < a / b) :
    Monotone (fun x : K ↦ a * x / b) := by
  intro x y hxy
  dsimp only
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left hxy hab.le

/-- If `0 < a / b` in a linearly ordered floor field, then `x ↦ ⌊a * x / b⌋` is monotone. -/
theorem monotone_floor_mul_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] {a b : K} (hab : 0 < a / b) :
    Monotone (fun x : K ↦ ⌊a * x / b⌋) :=
  (Int.gc_coe_floor (α := K)).monotone_u.comp (monotone_mul_div hab)

/-- If `0 < a / b` in a linearly ordered floor field, then `x ↦ ⌈a * x / b⌉` is monotone. -/
theorem monotone_ceil_mul_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] {a b : K} (hab : 0 < a / b) :
    Monotone (fun x : K ↦ ⌈a * x / b⌉) :=
  (Int.gc_ceil_coe (α := K)).monotone_l.comp (monotone_mul_div hab)

end LinearFloorCeilMonotonicity

section Witnesses

private lemma optRepCount_one_two_three : optRepCount ![1, 2] 3 = 2 := by
  have h3 : 3 ∈ AddSubmonoid.closure (Set.range ![1, 2]) :=
    mem_closure_range_iff.mpr ⟨![1, 1], by decide⟩
  refine (optRepCount_eq_iff h3 2).mpr ⟨⟨![1, 1], by decide, by decide⟩, ?_⟩
  rintro c ⟨x, hx_sum, rfl⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul] at hx_sum ⊢
  omega

private lemma optIntRepCount_neg_one_one_neg_two : optIntRepCount ![-1, 1] (-2) = 2 := by
  have hrep : ∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = -2 :=
    ⟨![2, 0], by decide⟩
  refine (optIntRepCount_eq_iff hrep 2).mpr ⟨⟨![2, 0], by decide, by decide⟩, ?_⟩
  rintro c ⟨x, hx_sum, rfl⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx_sum ⊢
  omega

/-- Positive denumerant and optimization witnesses: `Nat.denumerant ![5, 16, 19, 22] 32 = 2`,
`optRepCount ![1, 2] 3 = 2`, and `optIntRepCount ![-1, 1] (-2) = 2`. -/
theorem denumerant_witness :
    Nat.denumerant ![5, 16, 19, 22] 32 = 2 ∧
      optRepCount ![1, 2] 3 = 2 ∧
      optIntRepCount ![-1, 1] (-2) = 2 := by
  have hden : Nat.denumerant ![5, 16, 19, 22] 32 = 2 := by
    have hset : Nat.coinRepSet ![5, 16, 19, 22] 32 =
        {![2, 0, 0, 1], ![0, 2, 0, 0]} := by
      ext x
      simp only [Nat.mem_coinRepSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hx
        have hx3 : x 3 ≤ 1 := by omega
        have hx2 : x 2 ≤ 1 := by omega
        have hx1 : x 1 ≤ 2 := by omega
        interval_cases h3 : x 3 <;> interval_cases h2 : x 2 <;> interval_cases h1 : x 1
        all_goals
          first
          | omega
          | (have hx0 : x 0 = 2 := by omega
             left; ext i; fin_cases i <;> assumption)
          | (have hx0 : x 0 = 0 := by omega
             right; ext i; fin_cases i <;> assumption)
      · rintro (rfl | rfl) <;> decide
    have hne : (![2, 0, 0, 1] : Fin 4 → ℕ) ≠ ![0, 2, 0, 0] := by decide
    rw [Nat.denumerant_def, hset, Set.ncard_pair hne]
  exact ⟨hden, optRepCount_one_two_three, optIntRepCount_neg_one_one_neg_two⟩

/-- Negative witnesses on unrepresentable targets: `Nat.denumerant ![2, 4] 3 = 0`,
`optRepCount ![2, 4] 3 = 0`, and `optIntRepCount ![-2, 2] 3 = 0`. -/
theorem denumerant_unrepresentable_witness :
    Nat.denumerant ![2, 4] 3 = 0 ∧
      optRepCount ![2, 4] 3 = 0 ∧
      optIntRepCount ![-2, 2] 3 = 0 := by
  have hnot_nat : 3 ∉ AddSubmonoid.closure (Set.range ![2, 4]) := by
    rw [mem_closure_range_iff]
    rintro ⟨x, hx⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx
    omega
  have hnot_int : ¬ ∃ x : Fin 2 → ℕ, ∑ i, (![-2, 2] : Fin 2 → ℤ) i * (x i : ℤ) = 3 := by
    rintro ⟨x, hx⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx
    omega
  exact ⟨by simpa using denumerant_eq_zero_of_notMem hnot_nat,
    optRepCount_of_notMem _ hnot_nat,
    optIntRepCount_of_not_exists _ hnot_int⟩

/-- Shifted Apéry-minimum witness on `(5, 7, 9) = (5, 5 + 2 * 1, 5 + 2 * 2)` at residue `r = 3`,
giving `aperyMin 5 (2 * 3) = 16`, together with signed-`B` reduction on `(5, 3, 7)` giving
`aperyMin 5 (2 * 3) = 6`, and Shockley scaling on `(3, 2 * 5)` giving Frobenius number `17`. -/
theorem shift_intShift_shockley_witness :
    (AddSubmonoid.closure (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 +
      2 * ![1, 2] i)))).aperyMin 5 (2 * 3) =
      16 ∧
    (AddSubmonoid.closure (insert 5 (Set.range ![3, 7]))).aperyMin 5 (2 * 3) = 6 ∧
    (AddSubmonoid.closure (insert 3 (Set.range (fun i : Fin 1 ↦ 2 * ![5] i)))).numericalFrobenius =
      17 := by
  have hgcd_579 :
      Nat.setGcd (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 + 2 * ![1, 2] i))) = 1 := by
    refine Nat.dvd_one.mp ?_
    have h5 :
        Nat.setGcd (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 + 2 * ![1, 2] i))) ∣ 5 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 5 _)
    have h7 :
        Nat.setGcd (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 + 2 * ![1, 2] i))) ∣ 7 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 5 ⟨0, rfl⟩)
    have h2 :
        Nat.setGcd (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 + 2 * ![1, 2] i))) ∣ 2 :=
      (Nat.dvd_add_iff_right h5).mpr (show _ ∣ 5 + 2 from h7)
    exact (Nat.dvd_add_iff_right (dvd_add h2 h2)).mpr (show _ ∣ (2 + 2) + 1 from h5)
  have h3_mem : 3 ∈ AddSubmonoid.closure (Set.range ![1, 2]) :=
    mem_closure_range_iff.mpr ⟨![1, 1], by decide⟩
  have hshift :
      (AddSubmonoid.closure (insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 +
        2 * ![1, 2] i)))).aperyMin 5 (2 * 3) =
        16 := by
    rw [aperyMin_shift_eq_base (by decide) (by decide) (by decide) hgcd_579 h3_mem]
    · rw [optRepCount_one_two_three]
    · intro m _
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rw [optRepCount_one_two_three]
        nlinarith
  have hgcd_537 : Nat.setGcd (insert 5 (Set.range ![3, 7])) = 1 := by
    refine Nat.dvd_one.mp ?_
    have h5 : Nat.setGcd (insert 5 (Set.range ![3, 7])) ∣ 5 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 5 _)
    have h3 : Nat.setGcd (insert 5 (Set.range ![3, 7])) ∣ 3 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 5 ⟨0, rfl⟩)
    have h2 : Nat.setGcd (insert 5 (Set.range ![3, 7])) ∣ 2 :=
      (Nat.dvd_add_iff_right h3).mpr (show _ ∣ 3 + 2 from h5)
    exact (Nat.dvd_add_iff_right h2).mpr (show _ ∣ 2 + 1 from h3)
  have hsigned : (AddSubmonoid.closure (insert 5 (Set.range ![3, 7]))).aperyMin 5 (2 * 3) = 6 := by
    have hg : ∀ i : Fin 2, ((![3, 7] i : ℕ) : ℤ) = (1 : ℤ) * 5 + 2 * (![-1, 1] i) := by
      intro i; fin_cases i <;> decide
    have hm0 : ∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = 3 :=
      ⟨![0, 3], by decide⟩
    have hm1 : ∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = -2 :=
      ⟨![2, 0], by decide⟩
    have hopt0 : optIntRepCount ![-1, 1] 3 = 3 := by
      refine (optIntRepCount_eq_iff hm0 3).mpr ⟨⟨![0, 3], by decide, by decide⟩, ?_⟩
      rintro c ⟨x, hx_sum, rfl⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx_sum ⊢
      omega
    have hbound : ∀ (m : ℤ) (b₀ : ℤ),
        (∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = m * ↑5 + ↑3) →
        ((0 ≤ m ∧ b₀ = 21) ∨ (m < 0 ∧ b₀ = 6)) →
        b₀ ≤ (optIntRepCount ![-1, 1] (m * ↑5 + ↑3) : ℤ) * ((1 : ℤ) * ↑5) +
          (m * ↑5 + ↑3) * ↑2 := by
      rintro m b₀ hm_rep hcase
      obtain ⟨x, hx_sum, hcnt⟩ := exists_optIntRepCount_eq hm_rep
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx_sum hcnt
      have hcnt_z : (x 0 : ℤ) + x 1 = optIntRepCount ![-1, 1] (m * ↑5 + ↑3) := by
        exact_mod_cast hcnt
      norm_num at hx_sum hcnt_z ⊢
      rcases hcase with ⟨hm, rfl⟩ | ⟨hm, rfl⟩ <;> omega
    exact aperyMin_intShift_eq_min (a := 5) (d := 2) (h := 1) (r := 3)
      (by decide) (by decide) hg hgcd_537
      (m₀ := 0) (m₁ := -1) (by simpa using hm0) (by simpa using hm1)
      (t₀ := 21) (t₁ := 6)
      (by norm_num [hopt0])
      (by norm_num [optIntRepCount_neg_one_one_neg_two])
      (fun m hm hm_rep ↦ hbound m 21 hm_rep (Or.inl ⟨hm, rfl⟩))
      (fun m hm hm_rep ↦ hbound m 6 hm_rep (Or.inr ⟨hm, rfl⟩))
  have hgcd_3_10 : Nat.setGcd (insert 3 (Set.range (fun i : Fin 1 ↦ 2 * ![5] i))) = 1 := by
    refine Nat.dvd_one.mp ?_
    have h3 : Nat.setGcd (insert 3 (Set.range (fun i : Fin 1 ↦ 2 * ![5] i))) ∣ 3 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 3 _)
    have h10 : Nat.setGcd (insert 3 (Set.range (fun i : Fin 1 ↦ 2 * ![5] i))) ∣ 10 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 3 ⟨0, rfl⟩)
    have h9 : Nat.setGcd (insert 3 (Set.range (fun i : Fin 1 ↦ 2 * ![5] i))) ∣ 9 :=
      dvd_trans h3 (by decide : 3 ∣ 9)
    exact (Nat.dvd_add_iff_right h9).mpr (show _ ∣ 9 + 1 from h10)
  have hfrob35 : (AddSubmonoid.closure (insert 3 (Set.range (![5] : Fin 1 →
    ℕ)))).numericalFrobenius = 7 := by
    have hrange : Set.range (![5] : Fin 1 → ℕ) = {5} := by
      ext n; simp
    rw [hrange, show insert (3 : ℕ) ({5} : Set ℕ) = ({3, 5} : Set ℕ) by rfl,
      show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, ?_⟩
    · simp only [mem_closure_pair, smul_eq_mul, not_exists]
      intro x y
      omega
    · intro k hk
      exact (frobeniusNumber_iff.mp
        (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))).2 k (by omega)
  have hshock := numericalFrobenius_closure_insert_mul hgcd_3_10
  rw [hfrob35] at hshock
  rw [show ((2 : ℕ) : ℤ) * 7 + (((2 : ℕ) : ℤ) - 1) * ((3 : ℕ) : ℤ) = 17 by norm_num] at hshock
  exact ⟨hshift, hsigned, hshock⟩

end Witnesses

end Papers.arxiv_2303_07149
