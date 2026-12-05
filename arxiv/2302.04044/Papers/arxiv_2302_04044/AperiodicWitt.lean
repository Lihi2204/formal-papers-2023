module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04044.Defs

/-!
# The Integer-Indexed Aperiodic Witt Algebra $\mathfrak{W}(\mathcal{F}_{\alpha, \beta})$

Formalization of Section 4 (before Section 4.1) of Daniele Corradetti, David Chester,
Raymond Aschheim, and Klee Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 447–541, Tables 4–5).
All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Linear & basis API**: `AperiodicWitt.ofFinsupp_def`, `AperiodicWitt.toFinsupp_ofFinsupp`,
  `AperiodicWitt.ofFinsupp_toFinsupp`, `AperiodicWitt.ofFinsupp_injective`,
  `AperiodicWitt.instNontrivial`, `AperiodicWitt.gen_def`, `AperiodicWitt.toFinsupp_gen`,
  `AperiodicWitt.gen_injective`, `AperiodicWitt.gen_ne_zero`, `AperiodicWitt.basis_def`,
  `AperiodicWitt.basis_apply`.
- **Cutoff, table, bracket & Lie structure**: `wittCutoff_def`, `wittTable_def`,
  `aperiodicWittBracket_def`, `AperiodicWitt.bracket_gen`, `AperiodicWitt.bracket_skew`,
  `AperiodicWitt.bracket_self`, `wittCutoff_eq_one_iff_floor_add`, `IsAperiodicWittWindow`,
  `wittCutoff_mul_wittCutoff_eq_fibChi`, `aperiodicWitt_jacobi`,
  `aperiodicWitt_jacobi_of_nonneg_mul`, `AperiodicWitt.instLieRing`,
  `AperiodicWitt.instLieAlgebra`, `aperiodicWitt_nonvacuity`,
  `quasicrystalLieLinearEquivAperiodicWitt`, `not_map_lie_quasicrystalLieLinearEquivAperiodicWitt`.
- **Counterexample, separation, cutoff coeffs & Tables 4–5**:
  `not_jacobi_aperiodicWitt_half_zero`, `not_isLieAbelian_aperiodicWitt_zero_zero`,
  `not_isLieAbelian_aperiodicWitt_one_zero`, `gen_zero_mem_center_aperiodicWitt_one_zero`,
  `center_aperiodicWitt_zero_zero_eq_bot`, `not_nonempty_lieEquiv_zero_one`,
  `wittCutoff_zero_zero_two_neg_two`, `wittCutoff_one_zero_one_neg_one`,
  `wittCutoff_one_zero_two_neg_two`, `wittCutoff_zero_zero_table4_coeffs`,
  `wittCutoff_one_zero_table5_coeffs`, `aperiodicWitt_zero_zero_table4`,
  `aperiodicWitt_one_zero_table5`, `exists_int_and_not_irrational_toFinsupp_witt_bracket_gen`.
-/

namespace Papers.arxiv_2302_04044

open scoped Papers.arxiv_2302_04044

public section

open PaperLib

/-! ## Linear and Basis API for `AperiodicWitt` -/

namespace AperiodicWitt

section Zero
variable {R : Type*} {α : ℝ} {β : ℤ} [Zero R]
/-- Definitional unfolding of `AperiodicWitt.ofFinsupp`. -/
theorem ofFinsupp_def (x : ℤ →₀ R) : ofFinsupp (R := R) (α := α) (β := β) x = ⟨x⟩ := rfl
/-- Projecting `ofFinsupp x` recovers `x`. -/
theorem toFinsupp_ofFinsupp (x : ℤ →₀ R) :
    (ofFinsupp (R := R) (α := α) (β := β) x).toFinsupp = x := rfl
/-- Wrapping `u.toFinsupp` recovers `u`. -/
theorem ofFinsupp_toFinsupp (u : AperiodicWitt R α β) : ofFinsupp u.toFinsupp = u := rfl
/-- `AperiodicWitt.ofFinsupp` is injective. -/
theorem ofFinsupp_injective : Function.Injective (ofFinsupp (R := R) (α := α) (β := β)) :=
  fun _ _ h ↦ congrArg toFinsupp h
/-- Underlying coordinate vector of `0 : AperiodicWitt R α β` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero : (0 : AperiodicWitt R α β).toFinsupp = 0 := rfl
/-- Wrapping `0 : ℤ →₀ R` yields `0 : AperiodicWitt R α β`. -/
theorem ofFinsupp_zero : ofFinsupp (0 : ℤ →₀ R) = (0 : AperiodicWitt R α β) := rfl
/-- `AperiodicWitt R α β` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (AperiodicWitt R α β) :=
  ofFinsupp_injective.nontrivial
end Zero

section AddCommGroup
variable {R : Type*} {α : ℝ} {β : ℤ} [AddCommGroup R]
/-- Coordinate vector of `u + v` in `AperiodicWitt R α β`. -/
@[simp, grind =] theorem toFinsupp_add (u v : AperiodicWitt R α β) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := rfl
/-- Coordinate vector of `-u` in `AperiodicWitt R α β`. -/
@[simp, grind =] theorem toFinsupp_neg (u : AperiodicWitt R α β) :
    (-u).toFinsupp = -u.toFinsupp := rfl
/-- Coordinate vector of `u - v` in `AperiodicWitt R α β`. -/
@[simp, grind =] theorem toFinsupp_sub (u v : AperiodicWitt R α β) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := rfl
/-- Coordinate vector of `n • u` (`n : ℤ`) in `AperiodicWitt R α β`. -/
@[simp, grind =] theorem toFinsupp_zsmul (n : ℤ) (u : AperiodicWitt R α β) :
    (n • u).toFinsupp = n • u.toFinsupp := rfl
/-- `ofFinsupp` distributes over addition. -/
theorem ofFinsupp_add (x y : ℤ →₀ R) :
    (ofFinsupp (x + y) : AperiodicWitt R α β) = ofFinsupp x + ofFinsupp y := rfl
end AddCommGroup

section Module
variable {R : Type*} {α : ℝ} {β : ℤ} [Ring R]
/-- Coordinate vector of `r • u` (`r : R`) in `AperiodicWitt R α β`. -/
@[simp, grind =] theorem toFinsupp_smul (r : R) (u : AperiodicWitt R α β) :
    (r • u).toFinsupp = r • u.toFinsupp := rfl
/-- `ofFinsupp` distributes over scalar multiplication. -/
theorem ofFinsupp_smul (r : R) (x : ℤ →₀ R) :
    (ofFinsupp (r • x) : AperiodicWitt R α β) = r • ofFinsupp x := rfl
end Module

section Generators
variable (R : Type*) (α : ℝ) (β : ℤ)
/-- Underlying coordinate vector of `gen R α β n` is `Finsupp.single n 1`. -/
@[simp, grind =] theorem toFinsupp_gen [Zero R] [One R] (n : ℤ) :
    (gen R α β n).toFinsupp = Finsupp.single n 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]
/-- Over a nontrivial ring `R`, the generators `gen R α β n` are pairwise distinct. -/
theorem gen_injective [Ring R] [Nontrivial R] : Function.Injective (gen R α β) := fun m n h ↦ by
  have hc := congrArg (fun u : AperiodicWitt R α β ↦ u.toFinsupp m) h
  simp only [toFinsupp_gen, Finsupp.single_eq_same] at hc
  by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hc; exact one_ne_zero hc
/-- Over a nontrivial ring `R`, every generator `gen R α β n` is nonzero. -/
theorem gen_ne_zero [Ring R] [Nontrivial R] (n : ℤ) : gen R α β n ≠ 0 := fun h ↦ by
  have hc := congrArg (fun u : AperiodicWitt R α β ↦ u.toFinsupp n) h
  simp only [toFinsupp_gen, Finsupp.single_eq_same, toFinsupp_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hc; exact one_ne_zero hc
/-- Evaluation of `AperiodicWitt.basis` at `n : ℤ` yields `gen R α β n`. -/
@[simp, grind =] theorem basis_apply [Ring R] (n : ℤ) : basis R α β n = gen R α β n := by
  rw [basis_def, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, ofFinsuppLinearEquiv_apply,
    gen_def]
end Generators

end AperiodicWitt

/-! ## Cutoff Indicator, Structure Table, and Bilinear Bracket -/

section WittBracket

/-- Symmetry of `wittCutoff` in its integer indices. -/
theorem wittCutoff_comm (α : ℝ) (β n m : ℤ) : wittCutoff α β n m = wittCutoff α β m n := by
  simp only [wittCutoff_def, add_comm]
/-- `wittCutoff α β n m = 1` iff the sum of star coordinates lies in `(-1 + α + β, α + β]`. -/
@[simp, grind =] theorem wittCutoff_eq_one_iff (α : ℝ) (β n m : ℤ) :
    wittCutoff α β n m = 1 ↔ dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β) := by
  simp only [wittCutoff_def, GoldenRatioExpansion.fibChi_eq_one_iff]
/-- `wittCutoff α β n m = 0` iff the sum of star coordinates lies outside `(-1 + α + β, α + β]`. -/
@[simp, grind =] theorem wittCutoff_eq_zero_iff (α : ℝ) (β n m : ℤ) :
    wittCutoff α β n m = 0 ↔ dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) ∉ Set.Ioc (-1 + α + β) (α + β) := by
  simp only [wittCutoff_def, GoldenRatioExpansion.fibChi_eq_zero_iff]
/-- `wittCutoff α β n m` takes values in `{0, 1}`. -/
theorem wittCutoff_eq_zero_or_one (α : ℝ) (β n m : ℤ) :
    wittCutoff α β n m = 0 ∨ wittCutoff α β n m = 1 := by
  by_cases h : dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) ∈ Set.Ioc (-1 + α + β) (α + β)
  · exact Or.inr ((wittCutoff_eq_one_iff α β n m).mpr h)
  · exact Or.inl ((wittCutoff_eq_zero_iff α β n m).mpr h)
/-- Diagonal entries of `wittTable` vanish. -/
@[simp, grind =] theorem wittTable_self (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] (n : ℤ) :
    wittTable R α β n n = 0 := by simp [wittTable_def]
/-- Skew-symmetry of `wittTable`: `wittTable R α β n m + wittTable R α β m n = 0`. -/
theorem wittTable_add_swap (R : Type*) (α : ℝ) (β : ℤ) [CommRing R] (n m : ℤ) :
    wittTable R α β n m + wittTable R α β m n = 0 := by
  simp only [wittTable_def, wittCutoff_comm α β m n, add_comm m n, ← add_smul]
  rw [← Int.cast_add, show wittCutoff α β n m * (n - m) + wittCutoff α β n m * (m - n) = 0 by
    ring, Int.cast_zero, zero_smul]

namespace AperiodicWitt
variable {R : Type*} {α : ℝ} {β : ℤ} [CommRing R]
/-- Coordinate representation of `⁅u, v⁆` via `Finsupp.basisTableMul`. -/
@[simp, grind =] theorem toFinsupp_bracket (u v : AperiodicWitt R α β) :
    ⁅u, v⁆.toFinsupp = Finsupp.basisTableMul (wittTable R α β) u.toFinsupp v.toFinsupp := by
  rw [bracket_def, aperiodicWittBracket_def]; rfl
/-- Commutation relation on generators:
`[L_n, L_m] = (wittCutoff α β n m * (n - m) : ℤ) • L_{n + m}`. -/
@[simp, grind =] theorem bracket_gen (n m : ℤ) :
    ⁅gen R α β n, gen R α β m⁆ = (wittCutoff α β n m * (n - m) : ℤ) • gen R α β (n + m) := by
  apply AperiodicWitt.ext
  rw [toFinsupp_bracket, toFinsupp_gen, toFinsupp_gen, Finsupp.basisTableMul_single_one,
    wittTable_def, toFinsupp_zsmul, toFinsupp_gen, Int.cast_smul_eq_zsmul]
/-- Left additivity of the bracket on `AperiodicWitt R α β`. -/
@[simp] theorem bracket_add_left (u v w : AperiodicWitt R α β) :
    ⁅u + v, w⁆ = ⁅u, w⁆ + ⁅v, w⁆ := by simp [bracket_def]
/-- Right additivity of the bracket on `AperiodicWitt R α β`. -/
@[simp] theorem bracket_add_right (u v w : AperiodicWitt R α β) :
    ⁅u, v + w⁆ = ⁅u, v⁆ + ⁅u, w⁆ := by simp [bracket_def]
/-- Left `R`-linearity of the bracket on `AperiodicWitt R α β`. -/
@[simp] theorem bracket_smul_left (r : R) (u v : AperiodicWitt R α β) :
    ⁅r • u, v⁆ = r • ⁅u, v⁆ := by simp [bracket_def]
/-- Right `R`-linearity of the bracket on `AperiodicWitt R α β`. -/
@[simp] theorem bracket_smul_right (r : R) (u v : AperiodicWitt R α β) :
    ⁅u, r • v⁆ = r • ⁅u, v⁆ := by simp [bracket_def]
/-- Right negation of the bracket on `AperiodicWitt R α β`. -/
@[simp] theorem bracket_neg_right (u v : AperiodicWitt R α β) :
    ⁅u, -v⁆ = -⁅u, v⁆ := by simp [bracket_def]
/-- Right `ℤ`-linearity of the bracket on `AperiodicWitt R α β`. -/
theorem bracket_zsmul_right (k : ℤ) (u v : AperiodicWitt R α β) : ⁅u, k • v⁆ = k • ⁅u, v⁆ := by
  rw [← Int.cast_smul_eq_zsmul R k, bracket_smul_right, Int.cast_smul_eq_zsmul]
/-- Skew-symmetry `⁅u, v⁆ + ⁅v, u⁆ = 0` on `AperiodicWitt R α β`. -/
theorem bracket_add_swap (u v : AperiodicWitt R α β) : ⁅u, v⁆ + ⁅v, u⁆ = 0 := by
  have heq : aperiodicWittBracket R α β + (aperiodicWittBracket R α β).flip = 0 := by
    refine (basis R α β).ext fun n ↦ (basis R α β).ext fun m ↦ AperiodicWitt.ext ?_
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply, basis_apply,
      toFinsupp_add, toFinsupp_zero, aperiodicWittBracket_def, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, ofFinsuppLinearEquiv_symm_apply,
      toFinsupp_gen, Finsupp.basisTableMul_single_one, ofFinsuppLinearEquiv_apply,
      wittTable_add_swap]
  simpa [bracket_def] using DFunLike.congr_fun (DFunLike.congr_fun heq u) v
/-- Skew-symmetry `⁅u, v⁆ = -⁅v, u⁆` on `AperiodicWitt R α β`. -/
theorem bracket_skew (u v : AperiodicWitt R α β) : ⁅u, v⁆ = -⁅v, u⁆ :=
  eq_neg_of_add_eq_zero_left (bracket_add_swap u v)
/-- Alternating property `⁅u, u⁆ = 0` on `AperiodicWitt R α β` over any commutative ring `R`. -/
@[simp, grind =] theorem bracket_self (u : AperiodicWitt R α β) : ⁅u, u⁆ = 0 := by
  rcases u with ⟨x⟩; change ⁅ofFinsupp x, ofFinsupp x⁆ = 0
  induction x using Finsupp.induction with
  | zero => simp [bracket_def, ofFinsupp_zero]
  | single_add n a x _ _ ih =>
    let s : AperiodicWitt R α β := ofFinsupp (Finsupp.single n a)
    let u' : AperiodicWitt R α β := ofFinsupp x
    have hss : ⁅s, s⁆ = 0 := by
      apply AperiodicWitt.ext
      rw [toFinsupp_bracket, toFinsupp_ofFinsupp, Finsupp.basisTableMul_single, wittTable_self,
        smul_zero, toFinsupp_zero]
    change ⁅s + u', s + u'⁆ = 0
    rw [bracket_add_left, bracket_add_right, bracket_add_right, hss, ih, zero_add, add_zero,
      bracket_add_swap s u']
end AperiodicWitt
end WittBracket

/-! ## Floor Congruence, Window Condition, Jacobi Identity, and Lie Algebra -/

section JacobiAndLieAlgebra

private lemma fibExplicit_star_add_eq_of_wittCutoff_eq_one {α : ℝ} {β n m : ℤ}
    (h : wittCutoff α β n m = 1) :
    dirichletToReal (dirichletStar (fibExplicit α β n)) +
      dirichletToReal (dirichletStar (fibExplicit α β m)) =
      dirichletToReal (dirichletStar (fibExplicit α β (n + m))) :=
  GoldenRatioExpansion.fibExplicit_star_add_eq_of_mem_Ioc ((wittCutoff_eq_one_iff α β n m).mp h)

/-- Exact floor criterion for `wittCutoff α β n m = 1`. -/
theorem wittCutoff_eq_one_iff_floor_add (α : ℝ) (β n m : ℤ) :
    wittCutoff α β n m = 1 ↔ ⌊(n : ℝ) / Real.goldenRatio + α⌋ +
      ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β = ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋ := by
  constructor
  · intro h; have hdiff := GoldenRatioExpansion.fibExplicit_star_add_sub_mem_int α β n m
    rw [fibExplicit_star_add_eq_of_wittCutoff_eq_one h, sub_self] at hdiff
    have hz : ⌊(n : ℝ) / Real.goldenRatio + α⌋ + ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β -
        ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋ = 0 := by exact_mod_cast hdiff.symm
    omega
  · intro h; rw [wittCutoff_eq_one_iff]
    have hdiff := GoldenRatioExpansion.fibExplicit_star_add_sub_mem_int α β n m
    have hz : ((⌊(n : ℝ) / Real.goldenRatio + α⌋ + ⌊(m : ℝ) / Real.goldenRatio + α⌋ + β -
        ⌊((n + m : ℤ) : ℝ) / Real.goldenRatio + α⌋ : ℤ) : ℝ) = 0 := by
      exact_mod_cast sub_eq_zero.mpr h
    rw [hz, sub_eq_zero] at hdiff
    exact hdiff ▸ GoldenRatioExpansion.fibExplicit_star_mem_Ioc α β (n + m)

/-- For `(α, β) = (0, 0)`, `wittCutoff 0 0 0 m = 1`. -/
@[simp, grind =] theorem wittCutoff_zero_zero_zero_left (m : ℤ) : wittCutoff 0 0 0 m = 1 := by
  rw [wittCutoff_eq_one_iff_floor_add]; simp
/-- For `(α, β) = (0, 0)`, `wittCutoff 0 0 m 0 = 1`. -/
@[simp, grind =] theorem wittCutoff_zero_zero_zero_right (m : ℤ) : wittCutoff 0 0 m 0 = 1 := by
  rw [wittCutoff_comm, wittCutoff_zero_zero_zero_left]
/-- For `(α, β) = (1, 0)`, `wittCutoff 1 0 0 m = 0`. -/
@[simp, grind =] theorem wittCutoff_one_zero_zero_left (m : ℤ) : wittCutoff 1 0 0 m = 0 := by
  rcases wittCutoff_eq_zero_or_one 1 0 0 m with h0 | h1
  · exact h0
  · exfalso; rw [wittCutoff_eq_one_iff_floor_add] at h1
    simp only [Int.cast_zero, zero_div, zero_add, Int.floor_one, add_zero] at h1; omega
/-- For `(α, β) = (1, 0)`, `wittCutoff 1 0 m 0 = 0`. -/
@[simp, grind =] theorem wittCutoff_one_zero_zero_right (m : ℤ) : wittCutoff 1 0 m 0 = 0 := by
  rw [wittCutoff_comm, wittCutoff_one_zero_zero_left]

/-- Characterization of `IsAperiodicWittWindow α β` by endpoint-product nonnegativity. -/
@[simp, grind =] theorem isAperiodicWittWindow_iff {α : ℝ} {β : ℤ} :
    IsAperiodicWittWindow α β ↔ 0 ≤ (-1 + α + β) * (α + β) := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
/-- `(0, 0)` satisfies `IsAperiodicWittWindow`. -/
instance instIsAperiodicWittWindowZeroZero : IsAperiodicWittWindow 0 0 := ⟨by norm_num⟩
/-- `(1, 0)` satisfies `IsAperiodicWittWindow`. -/
instance instIsAperiodicWittWindowOneZero : IsAperiodicWittWindow 1 0 := ⟨by norm_num⟩
/-- `α = 0 ∨ α = 1` implies `IsAperiodicWittWindow α 0`. -/
theorem IsAperiodicWittWindow.of_zero_or_one {α : ℝ} (hα : α = 0 ∨ α = 1) :
    IsAperiodicWittWindow α 0 := ⟨by rcases hα with rfl | rfl <;> norm_num⟩

private lemma mem_Ioc_add_right_of_mul_nonneg {a b u v w : ℝ} (hab : 0 ≤ a * b)
    (hu : u ∈ Set.Ioc a b) (hv : v ∈ Set.Ioc a b) (hw : w ∈ Set.Ioc a b)
    (hsum : u + v + w ∈ Set.Ioc a b) : v + w ∈ Set.Ioc a b := by
  rw [Set.mem_Ioc] at hu hv hw hsum ⊢
  rcases mul_nonneg_iff.mp hab with ⟨ha, _⟩ | ⟨_, hb⟩
  · have := lt_of_le_of_lt ha hu.1; have := lt_of_le_of_lt ha hw.1; exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Under `[IsAperiodicWittWindow α β]`, every iterated cutoff product equals the symmetric
three-term cutoff `fibChi Ω (f(x) + f(y) + f(z))`. -/
theorem wittCutoff_mul_wittCutoff_eq_fibChi {α : ℝ} {β : ℤ} [hW : IsAperiodicWittWindow α β]
    (x y z : ℤ) :
    wittCutoff α β y z * wittCutoff α β x (y + z) =
      fibChi (Set.Ioc (-1 + α + β) (α + β))
        (dirichletToReal (dirichletStar (fibExplicit α β x)) +
          dirichletToReal (dirichletStar (fibExplicit α β y)) +
          dirichletToReal (dirichletStar (fibExplicit α β z))) := by
  set Ω : Set ℝ := Set.Ioc (-1 + α + β) (α + β)
  set fx := dirichletToReal (dirichletStar (fibExplicit α β x))
  set fy := dirichletToReal (dirichletStar (fibExplicit α β y))
  set fz := dirichletToReal (dirichletStar (fibExplicit α β z))
  by_cases hxyz : fx + fy + fz ∈ Ω
  · have hyz := mem_Ioc_add_right_of_mul_nonneg hW.nonneg_mul
      (GoldenRatioExpansion.fibExplicit_star_mem_Ioc α β x)
      (GoldenRatioExpansion.fibExplicit_star_mem_Ioc α β y)
      (GoldenRatioExpansion.fibExplicit_star_mem_Ioc α β z) hxyz
    have hfyz := GoldenRatioExpansion.fibExplicit_star_add_eq_of_mem_Ioc hyz
    have hx_yz : fx + dirichletToReal (dirichletStar (fibExplicit α β (y + z))) ∈ Ω := by
      rw [← hfyz, ← add_assoc]; exact hxyz
    rw [(wittCutoff_eq_one_iff α β y z).mpr hyz, (wittCutoff_eq_one_iff α β x (y + z)).mpr hx_yz,
      mul_one]
    exact (GoldenRatioExpansion.fibChi_of_mem hxyz).symm
  · rw [show fibChi = GoldenRatioExpansion.fibChi from rfl,
      GoldenRatioExpansion.fibChi_of_notMem hxyz]
    rcases wittCutoff_eq_zero_or_one α β y z with hc1 | hc1
    · simp [hc1]
    · have hfyz := fibExplicit_star_add_eq_of_wittCutoff_eq_one hc1
      have hx_yz : fx + dirichletToReal (dirichletStar (fibExplicit α β (y + z))) ∉ Ω := by
        rw [← hfyz, ← add_assoc]; exact hxyz
      simp [hc1, (wittCutoff_eq_zero_iff α β x (y + z)).mpr hx_yz]

/-- **Jacobi identity** for `AperiodicWitt R α β` whenever `[IsAperiodicWittWindow α β]`. -/
theorem aperiodicWitt_jacobi {R : Type*} {α : ℝ} {β : ℤ} [CommRing R] [IsAperiodicWittWindow α β]
    (u v w : AperiodicWitt R α β) : ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
  let B : AperiodicWitt R α β →ₗ[R] AperiodicWitt R α β →ₗ[R]
      AperiodicWitt R α β →ₗ[R] AperiodicWitt R α β :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆
              map_add' := fun _ _ ↦ by simp; abel
              map_smul' := fun _ _ ↦ by simp [smul_add] }
          map_add' := fun _ _ ↦ by ext1; simp; abel
          map_smul' := fun _ _ ↦ by ext1; simp [smul_add] }
      map_add' := fun _ _ ↦ by ext1; ext1; simp; abel
      map_smul' := fun _ _ ↦ by ext1; ext1; simp [smul_add] }
  have hB : B = 0 := (AperiodicWitt.basis R α β).ext fun x ↦
    (AperiodicWitt.basis R α β).ext fun y ↦ (AperiodicWitt.basis R α β).ext fun z ↦ by
      change ⁅AperiodicWitt.gen R α β x, ⁅AperiodicWitt.gen R α β y, AperiodicWitt.gen R α β z⁆⁆ +
        ⁅AperiodicWitt.gen R α β y, ⁅AperiodicWitt.gen R α β z, AperiodicWitt.gen R α β x⁆⁆ +
        ⁅AperiodicWitt.gen R α β z, ⁅AperiodicWitt.gen R α β x, AperiodicWitt.gen R α β y⁆⁆ = 0
      rw [AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen,
        AperiodicWitt.bracket_zsmul_right, AperiodicWitt.bracket_zsmul_right,
        AperiodicWitt.bracket_zsmul_right, AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen,
        AperiodicWitt.bracket_gen]
      simp only [smul_smul]
      rw [show x + (y + z) = x + y + z by ring, show y + (z + x) = x + y + z by ring,
        show z + (x + y) = x + y + z by ring, ← add_smul, ← add_smul]
      set fx := dirichletToReal (dirichletStar (fibExplicit α β x))
      set fy := dirichletToReal (dirichletStar (fibExplicit α β y))
      set fz := dirichletToReal (dirichletStar (fibExplicit α β z))
      have hc1 := wittCutoff_mul_wittCutoff_eq_fibChi (α := α) (β := β) x y z
      have hc2 := wittCutoff_mul_wittCutoff_eq_fibChi (α := α) (β := β) y z x
      have hc3 := wittCutoff_mul_wittCutoff_eq_fibChi (α := α) (β := β) z x y
      change _ = fibChi _ (fx + fy + fz) at hc1
      rw [show fy + fz + fx = fx + fy + fz by ring] at hc2
      rw [show fz + fx + fy = fx + fy + fz by ring] at hc3
      have hsum : wittCutoff α β y z * (y - z) * (wittCutoff α β x (y + z) * (x - (y + z))) +
          wittCutoff α β z x * (z - x) * (wittCutoff α β y (z + x) * (y - (z + x))) +
          wittCutoff α β x y * (x - y) * (wittCutoff α β z (x + y) * (z - (x + y))) = 0 := by
        calc _ = (wittCutoff α β y z * wittCutoff α β x (y + z)) * ((y - z) * (x - (y + z))) +
              (wittCutoff α β z x * wittCutoff α β y (z + x)) * ((z - x) * (y - (z + x))) +
              (wittCutoff α β x y * wittCutoff α β z (x + y)) * ((x - y) * (z - (x + y))) := by ring
          _ = _ := by rw [hc1, hc2, hc3]; ring
      rw [hsum, zero_smul]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hB u) v) w

/-- Direct unbundled Jacobi identity for `AperiodicWitt R α β` whenever
`(-1 + α + β) * (α + β) ≥ 0`. -/
theorem aperiodicWitt_jacobi_of_nonneg_mul {R : Type*} {α : ℝ} {β : ℤ} [CommRing R]
    (h : 0 ≤ (-1 + α + β) * (α + β)) (u v w : AperiodicWitt R α β) :
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
  let _ : IsAperiodicWittWindow α β := ⟨h⟩
  exact aperiodicWitt_jacobi u v w

namespace AperiodicWitt
variable {R : Type*} {α : ℝ} {β : ℤ} [CommRing R] [IsAperiodicWittWindow α β]
/-- `LieRing` instance on `AperiodicWitt R α β` whenever `[IsAperiodicWittWindow α β]`. -/
noncomputable instance instLieRing : LieRing (AperiodicWitt R α β) where
  add_lie := bracket_add_left; lie_add := bracket_add_right; lie_self := bracket_self
  leibniz_lie x y z := by
    have hjac := aperiodicWitt_jacobi x y z
    rw [bracket_skew z x, bracket_neg_right, bracket_skew z ⁅x, y⁆] at hjac
    exact eq_of_sub_eq_zero (by rw [← hjac]; abel)
/-- `LieAlgebra R` instance on `AperiodicWitt R α β` whenever `[IsAperiodicWittWindow α β]`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (AperiodicWitt R α β) where
  lie_smul := bracket_smul_right
end AperiodicWitt

/-- Joint non-vacuity witness for `AperiodicWitt ℝ 0 0` and `AperiodicWitt ℝ 1 0`. -/
theorem aperiodicWitt_nonvacuity :
    Nontrivial (AperiodicWitt ℝ 0 0) ∧ Nontrivial (AperiodicWitt ℝ 1 0) ∧
      IsAperiodicWittWindow 0 0 ∧ IsAperiodicWittWindow 1 0 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end JacobiAndLieAlgebra

/-! ## Linear Correspondence with `QuasicrystalLie` -/

section QuasicrystalCorrespondence

/-- Canonical $R$-linear equivalence between `QuasicrystalLie R (Set.Ioc (-1 + α + β) (α + β))`
and `AperiodicWitt R α β` matching `QuasicrystalLie.gen (fibExplicitEquiv α β n) ↦
AperiodicWitt.gen R α β n` (lines 519–521). -/
noncomputable def quasicrystalLieLinearEquivAperiodicWitt (R : Type*) [CommRing R]
    (α : ℝ) (β : ℤ) :
    QuasicrystalLie R (Set.Ioc (-1 + α + β) (α + β)) ≃ₗ[R] AperiodicWitt R α β :=
  ((QuasicrystalLie.ofFinsuppLinearEquiv R (Set.Ioc (-1 + α + β) (α + β))).symm.trans
    (Finsupp.domLCongr (fibExplicitEquiv α β).symm)).trans
    (AperiodicWitt.ofFinsuppLinearEquiv R α β)

/-- `quasicrystalLieLinearEquivAperiodicWitt` maps `QuasicrystalLie.gen (fibExplicitEquiv α β n)`
to `AperiodicWitt.gen R α β n`. -/
@[simp, grind =] theorem quasicrystalLieLinearEquivAperiodicWitt_apply_gen (R : Type*) [CommRing R]
    (α : ℝ) (β : ℤ) (n : ℤ) :
    quasicrystalLieLinearEquivAperiodicWitt R α β
        (QuasicrystalLie.gen (fibExplicitEquiv α β n)) = AperiodicWitt.gen R α β n := by
  change AperiodicWitt.ofFinsupp
    (Finsupp.equivMapDomain (fibExplicitEquiv α β).symm
      (Finsupp.single (fibExplicitEquiv α β n) 1)) = AperiodicWitt.ofFinsupp (Finsupp.single n 1)
  rw [Finsupp.equivMapDomain_single, Equiv.symm_apply_apply]

/-- `(quasicrystalLieLinearEquivAperiodicWitt R α β).symm` maps `AperiodicWitt.gen R α β n`
to `QuasicrystalLie.gen (fibExplicitEquiv α β n)`. -/
@[simp, grind =] theorem quasicrystalLieLinearEquivAperiodicWitt_symm_apply_gen (R : Type*)
    [CommRing R] (α : ℝ) (β : ℤ) (n : ℤ) :
    (quasicrystalLieLinearEquivAperiodicWitt R α β).symm (AperiodicWitt.gen R α β n) =
      QuasicrystalLie.gen (fibExplicitEquiv α β n) := by
  rw [LinearEquiv.symm_apply_eq, quasicrystalLieLinearEquivAperiodicWitt_apply_gen]

end QuasicrystalCorrespondence

/-! ## Palindrome Counterexample, Center Separation, and Tables 4–5 -/

section CounterexampleAndTables

private lemma floor_div_goldenRatio_add_eq_of_bounds {m k c1000 : ℤ} {c : ℝ}
    (hc : (c1000 : ℝ) = 1000 * c)
    (hloZ : 1000 * k ≤ m * (if 0 ≤ m then 618 else 619) + c1000)
    (hhiZ : m * (if 0 ≤ m then 619 else 618) + c1000 < 1000 * (k + 1)) :
    ⌊(m : ℝ) / Real.goldenRatio + c⌋ = k := by
  have h1 : (2236 / 1000 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < (2238 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hinv : 1 / Real.goldenRatio = (Real.sqrt 5 - 1) / 2 := by
    rw [one_div, Real.inv_goldenRatio, Real.goldenConj]; ring
  have hlo : (618 / 1000 : ℝ) < 1 / Real.goldenRatio := by rw [hinv]; linarith
  have hhi : 1 / Real.goldenRatio < (619 / 1000 : ℝ) := by rw [hinv]; linarith
  rw [Int.floor_eq_iff, div_eq_mul_one_div]
  by_cases hm0 : 0 ≤ m
  · have ha : (1000 : ℝ) * k ≤ m * 618 + c1000 := by
      exact_mod_cast (by simpa [hm0] using hloZ : 1000 * k ≤ m * 618 + c1000)
    have hb : (m : ℝ) * 619 + c1000 < 1000 * ((k : ℝ) + 1) := by
      exact_mod_cast (by simpa [hm0] using hhiZ : m * 619 + c1000 < 1000 * (k + 1))
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hlo.le (by exact_mod_cast hm0 : (0 : ℝ) ≤ m)],
      by linarith [mul_le_mul_of_nonneg_left hhi.le (by exact_mod_cast hm0 : (0 : ℝ) ≤ m)]⟩
  · have ha : (1000 : ℝ) * k ≤ m * 619 + c1000 := by
      exact_mod_cast (by simpa [hm0] using hloZ : 1000 * k ≤ m * 619 + c1000)
    have hb : (m : ℝ) * 618 + c1000 < 1000 * ((k : ℝ) + 1) := by
      exact_mod_cast (by simpa [hm0] using hhiZ : m * 618 + c1000 < 1000 * (k + 1))
    have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hm0
    exact ⟨by linarith [mul_le_mul_of_nonpos_left hhi.le hmR],
      by linarith [mul_le_mul_of_nonpos_left hlo.le hmR]⟩

private def kHalf : ℤ → ℤ
  | -4 => -2 | -3 => -2 | -2 => -1 | -1 => -1 | 0 => 0
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | _ => 0

private lemma floor_div_goldenRatio_add_half_eq_kHalf {m : ℤ} (hm : -4 ≤ m ∧ m ≤ 4) :
    ⌊(m : ℝ) / Real.goldenRatio + 1 / 2⌋ = kHalf m := by
  have hm_mem : m ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcheck : ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).all
      (fun n ↦ decide (1000 * kHalf n ≤ n * (if 0 ≤ n then 618 else 619) + 500 ∧
        n * (if 0 ≤ n then 619 else 618) + 500 < 1000 * (kHalf n + 1))) = true := by decide
  have hall := decide_eq_true_eq.mp ((List.all_eq_true.mp hcheck) m hm_mem)
  exact floor_div_goldenRatio_add_eq_of_bounds (by norm_num) hall.1 hall.2

private lemma wittCutoff_half_zero_eq_of_mem {n m : ℤ}
    (hn : -4 ≤ n ∧ n ≤ 4) (hm : -4 ≤ m ∧ m ≤ 4) (hnm : -4 ≤ n + m ∧ n + m ≤ 4) :
    wittCutoff (1 / 2) 0 n m = if kHalf n + kHalf m = kHalf (n + m) then 1 else 0 := by
  split_ifs with h
  · rw [wittCutoff_eq_one_iff_floor_add, add_zero, floor_div_goldenRatio_add_half_eq_kHalf hn,
      floor_div_goldenRatio_add_half_eq_kHalf hm,
      floor_div_goldenRatio_add_half_eq_kHalf hnm, h]
  · rcases wittCutoff_eq_zero_or_one (1 / 2) 0 n m with h0 | h1
    · exact h0
    · exfalso; rw [wittCutoff_eq_one_iff_floor_add, add_zero,
        floor_div_goldenRatio_add_half_eq_kHalf hn, floor_div_goldenRatio_add_half_eq_kHalf hm,
        floor_div_goldenRatio_add_half_eq_kHalf hnm] at h1; exact h h1

/-- Failure of the Jacobi identity for the palindrome chain `α = 1 / 2, β = 0` over every
nontrivial commutative ring `R`, witnessed by `(-3, -1, 1)` and `(-2, -1, 2)`. -/
theorem not_jacobi_aperiodicWitt_half_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ x y z : AperiodicWitt R (1 / 2) 0, ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  have triple {x y z c : ℤ} (hx : -4 ≤ x ∧ x ≤ 4) (hy : -4 ≤ y ∧ y ≤ 4) (hz : -4 ≤ z ∧ z ≤ 4)
      (hyz : -4 ≤ y + z ∧ y + z ≤ 4) (hzx : -4 ≤ z + x ∧ z + x ≤ 4)
      (hxy : -4 ≤ x + y ∧ x + y ≤ 4) (hxyz : -4 ≤ x + y + z ∧ x + y + z ≤ 4)
      (hval : (if kHalf x + kHalf (y + z) = kHalf (x + y + z) then 1 else 0) * (x - (y + z)) *
            ((if kHalf y + kHalf z = kHalf (y + z) then 1 else 0) * (y - z)) +
          (if kHalf y + kHalf (z + x) = kHalf (x + y + z) then 1 else 0) * (y - (z + x)) *
            ((if kHalf z + kHalf x = kHalf (z + x) then 1 else 0) * (z - x)) +
          (if kHalf z + kHalf (x + y) = kHalf (x + y + z) then 1 else 0) * (z - (x + y)) *
            ((if kHalf x + kHalf y = kHalf (x + y) then 1 else 0) * (x - y)) = c) :
      ⁅AperiodicWitt.gen R (1 / 2) 0 x,
          ⁅AperiodicWitt.gen R (1 / 2) 0 y, AperiodicWitt.gen R (1 / 2) 0 z⁆⁆ +
        ⁅AperiodicWitt.gen R (1 / 2) 0 y,
          ⁅AperiodicWitt.gen R (1 / 2) 0 z, AperiodicWitt.gen R (1 / 2) 0 x⁆⁆ +
        ⁅AperiodicWitt.gen R (1 / 2) 0 z,
          ⁅AperiodicWitt.gen R (1 / 2) 0 x, AperiodicWitt.gen R (1 / 2) 0 y⁆⁆ =
        c • AperiodicWitt.gen R (1 / 2) 0 (x + y + z) := by
    rw [AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen,
      AperiodicWitt.bracket_zsmul_right, AperiodicWitt.bracket_zsmul_right,
      AperiodicWitt.bracket_zsmul_right, AperiodicWitt.bracket_gen, AperiodicWitt.bracket_gen,
      AperiodicWitt.bracket_gen]
    simp only [smul_smul]
    rw [show x + (y + z) = x + y + z by ring, show y + (z + x) = x + y + z by ring,
      show z + (x + y) = x + y + z by ring, ← add_smul, ← add_smul,
      wittCutoff_half_zero_eq_of_mem hy hz hyz, wittCutoff_half_zero_eq_of_mem hz hx hzx,
      wittCutoff_half_zero_eq_of_mem hx hy hxy,
      wittCutoff_half_zero_eq_of_mem hx hyz ⟨by omega, by omega⟩,
      wittCutoff_half_zero_eq_of_mem hy hzx ⟨by omega, by omega⟩,
      wittCutoff_half_zero_eq_of_mem hz hxy ⟨by omega, by omega⟩,
      show x + (y + z) = x + y + z by ring, show y + (z + x) = x + y + z by ring,
      show z + (x + y) = x + y + z by ring]
    congr 1; linarith
  intro h
  have h1 := triple (x := -3) (y := -1) (z := 1) (c := 10)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  have h2 := triple (x := -2) (y := -1) (z := 2) (c := -9)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  rw [h _ _ _] at h1; rw [h _ _ _] at h2
  have hc1 := congrArg (fun u : AperiodicWitt R (1 / 2) 0 ↦ u.toFinsupp (-3)) h1.symm
  have hc2 := congrArg (fun u : AperiodicWitt R (1 / 2) 0 ↦ u.toFinsupp (-1)) h2.symm
  simp only [AperiodicWitt.toFinsupp_zsmul, AperiodicWitt.toFinsupp_gen,
    show (-3 : ℤ) + -1 + 1 = -3 by norm_num, show (-2 : ℤ) + -1 + 2 = -1 by norm_num,
    Finsupp.coe_smul, AperiodicWitt.toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply] at hc1 hc2
  exact one_ne_zero (calc (1 : R) = (10 : R) + (-9 : R) := by norm_num
    _ = 0 := by rw [(by simpa using hc1 : (10 : R) = 0), (by simpa using hc2 : (-9 : R) = 0),
      add_zero])

/-- `AperiodicWitt R 0 0` is non-abelian over every nontrivial commutative ring `R`. -/
theorem not_isLieAbelian_aperiodicWitt_zero_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (AperiodicWitt R 0 0) := by
  intro h; have h01 : ⁅AperiodicWitt.gen R 0 0 0, AperiodicWitt.gen R 0 0 1⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  rw [AperiodicWitt.bracket_gen, wittCutoff_zero_zero_zero_left, one_mul, zero_sub, zero_add,
    neg_one_zsmul, neg_eq_zero] at h01
  exact AperiodicWitt.gen_ne_zero R 0 0 1 h01

/-- Lookup table of `⌊m / φ⌋` for `-4 ≤ m ≤ 11` used to evaluate Tables 4–7. -/
def kZero : ℤ → ℤ
  | -4 => -3 | -3 => -2 | -2 => -2 | -1 => -1 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4 | 8 => 4 | 9 => 5 | 10 => 6 | 11 => 6 | _ => 0

/-- Exact value of `⌊m / Real.goldenRatio⌋` on `[-4, 11]` given by `kZero m`. -/
theorem floor_div_goldenRatio_eq_kZero {m : ℤ} (hm : -4 ≤ m ∧ m ≤ 11) :
    ⌊(m : ℝ) / Real.goldenRatio⌋ = kZero m := by
  have hm_mem : m ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcheck : ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℤ).all
      (fun n ↦ decide (1000 * kZero n ≤ n * (if 0 ≤ n then 618 else 619) + 0 ∧
        n * (if 0 ≤ n then 619 else 618) + 0 < 1000 * (kZero n + 1))) = true := by decide
  have hall := decide_eq_true_eq.mp ((List.all_eq_true.mp hcheck) m hm_mem)
  simpa using floor_div_goldenRatio_add_eq_of_bounds (c := 0) (by norm_num) hall.1 hall.2

private lemma wittCutoff_nat_zero_eq_of_mem (c : ℤ) {n m : ℤ}
    (hn : -4 ≤ n ∧ n ≤ 11) (hm : -4 ≤ m ∧ m ≤ 11) (hnm : -4 ≤ n + m ∧ n + m ≤ 11) :
    wittCutoff (c : ℝ) 0 n m = if kZero n + kZero m + c = kZero (n + m) then 1 else 0 := by
  have hfl {k : ℤ} (hk : -4 ≤ k ∧ k ≤ 11) : ⌊(k : ℝ) / Real.goldenRatio + (c : ℝ)⌋ =
      kZero k + c := by rw [Int.floor_add_intCast, floor_div_goldenRatio_eq_kZero hk]
  split_ifs with h
  · rw [wittCutoff_eq_one_iff_floor_add, add_zero, hfl hn, hfl hm, hfl hnm]; omega
  · rcases wittCutoff_eq_zero_or_one (c : ℝ) 0 n m with h0 | h1
    · exact h0
    · exfalso; rw [wittCutoff_eq_one_iff_floor_add, add_zero, hfl hn, hfl hm, hfl hnm] at h1
      exact h (by omega)

/-- Exact formula for `wittCutoff 0 0 n m` when `n, m, n + m ∈ [-4, 11]`. -/
theorem wittCutoff_zero_zero_eq_of_mem {n m : ℤ}
    (hn : -4 ≤ n ∧ n ≤ 11) (hm : -4 ≤ m ∧ m ≤ 11) (hnm : -4 ≤ n + m ∧ n + m ≤ 11) :
    wittCutoff 0 0 n m = if kZero n + kZero m = kZero (n + m) then 1 else 0 := by
  simpa using wittCutoff_nat_zero_eq_of_mem 0 hn hm hnm

/-- Exact formula for `wittCutoff 1 0 n m` when `n, m, n + m ∈ [-4, 11]`. -/
theorem wittCutoff_one_zero_eq_of_mem {n m : ℤ}
    (hn : -4 ≤ n ∧ n ≤ 11) (hm : -4 ≤ m ∧ m ≤ 11) (hnm : -4 ≤ n + m ∧ n + m ≤ 11) :
    wittCutoff 1 0 n m = if kZero n + kZero m + 1 = kZero (n + m) then 1 else 0 := by
  simpa using wittCutoff_nat_zero_eq_of_mem 1 hn hm hnm

/-- Cutoff evaluation `wittCutoff 0 0 2 (-2) = 0`. -/
theorem wittCutoff_zero_zero_two_neg_two : wittCutoff 0 0 2 (-2) = 0 := by
  rw [wittCutoff_zero_zero_eq_of_mem (by omega) (by omega) (by omega)]
  decide

/-- Cutoff evaluation `wittCutoff 1 0 1 (-1) = 1`. -/
theorem wittCutoff_one_zero_one_neg_one : wittCutoff 1 0 1 (-1) = 1 := by
  rw [wittCutoff_one_zero_eq_of_mem (by omega) (by omega) (by omega)]
  decide

/-- Cutoff evaluation `wittCutoff 1 0 2 (-2) = 1`. -/
theorem wittCutoff_one_zero_two_neg_two : wittCutoff 1 0 2 (-2) = 1 := by
  rw [wittCutoff_one_zero_eq_of_mem (by omega) (by omega) (by omega)]
  decide

/-- `AperiodicWitt R 1 0` is non-abelian over every nontrivial commutative ring `R`. -/
theorem not_isLieAbelian_aperiodicWitt_one_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (AperiodicWitt R 1 0) := by
  intro h; have h23 : ⁅AperiodicWitt.gen R 1 0 2, AperiodicWitt.gen R 1 0 3⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  have hc : wittCutoff 1 0 2 3 = 1 := by
    rw [wittCutoff_one_zero_eq_of_mem (by omega) (by omega) (by omega)]; decide
  rw [AperiodicWitt.bracket_gen, hc, one_mul, show (2 : ℤ) - 3 = -1 by norm_num,
    show (2 : ℤ) + 3 = 5 by norm_num, neg_one_zsmul, neg_eq_zero] at h23
  exact AperiodicWitt.gen_ne_zero R 1 0 5 h23

/-- `AperiodicWitt.gen R 1 0 0` belongs to `LieAlgebra.center R (AperiodicWitt R 1 0)`. -/
theorem gen_zero_mem_center_aperiodicWitt_one_zero (R : Type*) [CommRing R] :
    AperiodicWitt.gen R 1 0 0 ∈ LieAlgebra.center R (AperiodicWitt R 1 0) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro u
  let F : AperiodicWitt R 1 0 →ₗ[R] AperiodicWitt R 1 0 :=
    { toFun := fun x ↦ ⁅x, AperiodicWitt.gen R 1 0 0⁆
      map_add' := fun x y ↦ add_lie x y _, map_smul' := fun r x ↦ smul_lie r x _ }
  have hF : F = 0 := (AperiodicWitt.basis R 1 0).ext fun m ↦ by
    change ⁅AperiodicWitt.gen R 1 0 m, AperiodicWitt.gen R 1 0 0⁆ = 0
    rw [AperiodicWitt.bracket_gen, wittCutoff_one_zero_zero_right, zero_mul, zero_zsmul]
  exact DFunLike.congr_fun hF u

private lemma natFib_div_goldenRatio (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) / Real.goldenRatio = (Nat.fib n : ℝ) - Real.goldenConj ^ (n + 1) := by
  have hfib := Real.fib_succ_sub_goldenRatio_mul_fib (n + 1)
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  have hdiv : (Nat.fib (n + 1) : ℝ) / Real.goldenRatio =
      Real.goldenRatio * Nat.fib (n + 1) - Nat.fib (n + 1) := by rw [div_eq_mul_inv, hinv]; ring
  have hsuccR : (Nat.fib (n + 2) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) := by
    exact_mod_cast (by rw [Nat.fib_add_two, add_comm] : Nat.fib (n + 2) =
      Nat.fib (n + 1) + Nat.fib n)
  linarith [hfib, hdiv, hsuccR]

private lemma goldenRatio_inv_fib_odd (r : ℕ) : (Nat.fib (2 * r + 1) : ℝ) / Real.goldenRatio =
    (Nat.fib (2 * r) : ℝ) + (Real.goldenRatio⁻¹) ^ (2 * r + 1) := by
  rw [natFib_div_goldenRatio, show Real.goldenConj = -Real.goldenRatio⁻¹ by
    linarith [Real.inv_goldenRatio], neg_pow, Odd.neg_one_pow ⟨r, rfl⟩]; ring

private lemma goldenRatio_inv_fib_even {r : ℕ} (hr : 1 ≤ r) :
    -(Nat.fib (2 * r) : ℝ) / Real.goldenRatio =
      -(Nat.fib (2 * r - 1) : ℝ) + (Real.goldenRatio⁻¹) ^ (2 * r) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * r ≠ 0)
  rw [neg_div, hk, Nat.succ_sub_one, natFib_div_goldenRatio,
    show Real.goldenConj = -Real.goldenRatio⁻¹ by linarith [Real.inv_goldenRatio],
    show k + 1 = 2 * r from hk.symm, neg_pow, Even.neg_one_pow ⟨r, by omega⟩, one_mul,
    sub_eq_add_neg, neg_add_rev, neg_neg, add_comm, ← hk]

private lemma bracket_gen_toFinsupp_add (R : Type*) [CommRing R] (k M : ℤ)
    (u : AperiodicWitt R 0 0) :
    ⁅AperiodicWitt.gen R 0 0 k, u⁆.toFinsupp (k + M) =
      ((wittCutoff 0 0 k M * (k - M) : ℤ) : R) * u.toFinsupp M := by
  let L₁ : AperiodicWitt R 0 0 →ₗ[R] R :=
    { toFun := fun x ↦ ⁅AperiodicWitt.gen R 0 0 k, x⁆.toFinsupp (k + M)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let L₂ : AperiodicWitt R 0 0 →ₗ[R] R :=
    { toFun := fun x ↦ ((wittCutoff 0 0 k M * (k - M) : ℤ) : R) * x.toFinsupp M
      map_add' := fun _ _ ↦ by simp [mul_add], map_smul' := fun _ _ ↦ by simp; ring }
  have heq : L₁ = L₂ := (AperiodicWitt.basis R 0 0).ext fun m ↦ by
    change ⁅AperiodicWitt.gen R 0 0 k, AperiodicWitt.gen R 0 0 m⁆.toFinsupp (k + M) =
      ((wittCutoff 0 0 k M * (k - M) : ℤ) : R) * (AperiodicWitt.gen R 0 0 m).toFinsupp M
    rw [AperiodicWitt.bracket_gen, AperiodicWitt.toFinsupp_zsmul, AperiodicWitt.toFinsupp_gen,
      AperiodicWitt.toFinsupp_gen, ← Int.cast_smul_eq_zsmul R, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    by_cases hm : m = M
    · subst hm; simp
    · rw [Finsupp.single_apply, ite_eq_right (by omega), Finsupp.single_apply, ite_eq_right hm,
        mul_zero]
  exact DFunLike.congr_fun heq u

/-- `AperiodicWitt R 0 0` has trivial center over every commutative ring `R`. -/
theorem center_aperiodicWitt_zero_zero_eq_bot (R : Type*) [CommRing R] :
    LieAlgebra.center R (AperiodicWitt R 0 0) = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [LieSubmodule.mem_bot]; apply AperiodicWitt.ext; ext M
  rw [AperiodicWitt.toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hcomm (k : ℤ) : ((wittCutoff 0 0 k M * (k - M) : ℤ) : R) * u.toFinsupp M = 0 := by
    have h0 : ⁅AperiodicWitt.gen R 0 0 k, u⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule R _ _ _).mp hu (AperiodicWitt.gen R 0 0 k)
    have hc := congrArg (fun x : AperiodicWitt R 0 0 ↦ x.toFinsupp (k + M)) h0
    rw [bracket_gen_toFinsupp_add] at hc; simpa using hc
  have hM0 : ((M : ℤ) : R) * u.toFinsupp M = 0 := by
    have h0 := hcomm 0
    rwa [wittCutoff_zero_zero_zero_left, one_mul, zero_sub, Int.cast_neg, neg_mul,
      neg_eq_zero] at h0
  have hfM := GoldenRatioExpansion.fibExplicit_star_mem_Ioc 0 0 M
  simp only [Int.cast_zero, add_zero, Set.mem_Ioc] at hfM
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (by linarith : 0 < 1 + dirichletToReal (dirichletStar (fibExplicit 0 0 M))) hinv_lt
  let r : ℕ := N + 1
  have cut_of (k fl : ℤ) (e : ℕ) (he : N ≤ e) (he1 : 1 ≤ e)
      (heq : (k : ℝ) / Real.goldenRatio = (fl : ℝ) + (Real.goldenRatio⁻¹) ^ e) :
      wittCutoff 0 0 k M = 1 := by
    have := pow_le_pow_of_le_one hinv_pos.le hinv_lt.le he
    have := pow_lt_one₀ hinv_pos.le hinv_lt (by omega : e ≠ 0)
    have hfl : ⌊(k : ℝ) / Real.goldenRatio⌋ = fl := by
      rw [Int.floor_eq_iff, heq]; exact ⟨by linarith [pow_pos hinv_pos e], by linarith⟩
    rw [wittCutoff_eq_one_iff, GoldenRatioExpansion.dirichletToReal_dirichletStar_eq_sub_div,
      GoldenRatioExpansion.fibExplicit_re, GoldenRatioExpansion.fibExplicit_im]
    simp only [Int.cast_zero, add_zero, hfl]; rw [heq]; simp only [Set.mem_Ioc]
    exact ⟨by linarith, by linarith [pow_pos hinv_pos e]⟩
  have hc1 := cut_of (Nat.fib (2 * r + 1)) (Nat.fib (2 * r)) (2 * r + 1) (by omega) (by omega)
    (by push_cast; exact goldenRatio_inv_fib_odd r)
  have hc2 := cut_of (-(Nat.fib (2 * r) : ℤ)) (-(Nat.fib (2 * r - 1) : ℤ)) (2 * r) (by omega)
    (by omega) (by push_cast; exact goldenRatio_inv_fib_even (Nat.succ_pos N))
  have hk1 : ((Nat.fib (2 * r + 1) : ℤ) • u.toFinsupp M) = 0 := by
    have h1 := hcomm (Nat.fib (2 * r + 1) : ℤ)
    rw [hc1, one_mul, Int.cast_sub, sub_mul, hM0, sub_zero] at h1; simpa [zsmul_eq_mul] using h1
  have hk2 : ((Nat.fib (2 * r) : ℤ) • u.toFinsupp M) = 0 := by
    have h2 := hcomm (-(Nat.fib (2 * r) : ℤ))
    rw [hc2, one_mul, Int.cast_sub, Int.cast_neg, sub_mul, hM0, sub_zero, neg_mul,
      neg_eq_zero] at h2; simpa [zsmul_eq_mul] using h2
  have hbez := Nat.gcd_eq_gcd_ab (Nat.fib (2 * r)) (Nat.fib (2 * r + 1))
  rw [(Nat.fib_coprime_fib_succ (2 * r)).gcd_eq_one, Nat.cast_one] at hbez
  simpa using (by rw [hbez, add_zsmul, mul_comm (Nat.fib (2 * r) : ℤ),
    mul_comm (Nat.fib (2 * r + 1) : ℤ), mul_zsmul, mul_zsmul, hk2, hk1, zsmul_zero,
    zsmul_zero, add_zero] : (1 : ℤ) • u.toFinsupp M = 0)

/-- `AperiodicWitt R 0 0` and `AperiodicWitt R 1 0` are not isomorphic as `R`-Lie algebras over
any nontrivial commutative ring `R`. -/
theorem not_nonempty_lieEquiv_zero_one (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Nonempty (AperiodicWitt R 0 0 ≃ₗ⁅R⁆ AperiodicWitt R 1 0) := by
  rintro ⟨e⟩
  set z : AperiodicWitt R 0 0 := e.symm (AperiodicWitt.gen R 1 0 0)
  have hz_center : z ∈ LieAlgebra.center R (AperiodicWitt R 0 0) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x; apply e.injective
    rw [LieHom.map_lie, map_zero, show e.toLieHom z = AperiodicWitt.gen R 1 0 0 by simp [z]]
    exact (LieModule.mem_maxTrivSubmodule R _ _ _).mp
      (gen_zero_mem_center_aperiodicWitt_one_zero R) (e.toLieHom x)
  rw [center_aperiodicWitt_zero_zero_eq_bot, LieSubmodule.mem_bot] at hz_center
  exact AperiodicWitt.gen_ne_zero R 1 0 0
    (by calc AperiodicWitt.gen R 1 0 0 = e z := by simp [z]
      _ = e 0 := by rw [hz_center]
      _ = 0 := map_zero e)

private abbrev rows4 : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
private abbrev cols4 : List ℤ := [0, 1, 2, 3, 4, 5, 6, 7]

private lemma table_eval_eq (R : Type*) [CommRing R] (α : ℝ) (f : ℤ → ℤ → ℤ)
    (hf : ∀ m, -4 ≤ m ∧ m ≤ 4 → ∀ n, 0 ≤ n ∧ n ≤ 7 → wittCutoff α 0 m n = f m n) :
    rows4.map (fun m ↦ cols4.map (fun n ↦
      ⁅AperiodicWitt.gen R α 0 m, AperiodicWitt.gen R α 0 n⁆)) =
      rows4.map (fun m ↦ cols4.map (fun n ↦
        (f m n * (m - n)) • AperiodicWitt.gen R α 0 (m + n))) := by
  refine List.map_congr_left fun m hm ↦ List.map_congr_left fun n hn ↦ ?_
  have hm' : -4 ≤ m ∧ m ≤ 4 := by
    simp only [rows4, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  have hn' : 0 ≤ n ∧ n ≤ 7 := by
    simp only [cols4, List.mem_cons, List.not_mem_nil, or_false] at hn; omega
  rw [AperiodicWitt.bracket_gen, hf m hm' n hn']

/-- Exact `(wittCutoff 0 0 m n * (m - n), m + n)` coefficient matrix for Table 4
(`m ∈ [-4, 4]`, `n ∈ [0, 7]`). -/
theorem wittCutoff_zero_zero_table4_coeffs :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ (wittCutoff 0 0 m n * (m - n), m + n))) =
      [ [(-4, -4), (0, -3), (-6, -2), (0, -1), (0, 0), (-9, 1), (0, 2), (-11, 3)],
        [(-3, -3), (-4, -2), (-5, -1), (0, 0), (-7, 1), (-8, 2), (-9, 3), (-10, 4)],
        [(-2, -2), (0, -1), (0, 0), (0, 1), (0, 2), (-7, 3), (0, 4), (0, 5)],
        [(-1, -1), (0, 0), (-3, 1), (0, 2), (-5, 3), (-6, 4), (0, 5), (-8, 6)],
        [(0, 0), (-1, 1), (-2, 2), (-3, 3), (-4, 4), (-5, 5), (-6, 6), (-7, 7)],
        [(1, 1), (0, 2), (-1, 3), (0, 4), (0, 5), (-4, 6), (0, 7), (-6, 8)],
        [(2, 2), (1, 3), (0, 4), (0, 5), (-2, 6), (-3, 7), (-4, 8), (-5, 9)],
        [(3, 3), (0, 4), (0, 5), (0, 6), (0, 7), (-2, 8), (0, 9), (0, 10)],
        [(4, 4), (0, 5), (2, 6), (0, 7), (0, 8), (-1, 9), (0, 10), (-3, 11)] ] := by
  trans ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map
        (fun n ↦ ((if kZero m + kZero n = kZero (m + n) then 1 else 0) * (m - n), m + n)))
  · refine List.map_congr_left fun m hm ↦ List.map_congr_left fun n hn ↦ ?_
    have hm' : -4 ≤ m ∧ m ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    have hn' : 0 ≤ n ∧ n ≤ 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; omega
    rw [wittCutoff_zero_zero_eq_of_mem ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
  · simp only [kZero, List.map_cons, List.map_nil, zero_add, add_zero, zero_sub, sub_zero,
      sub_self, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, reduceIte,
      one_mul, zero_mul]

/-- Exact `(wittCutoff 1 0 m n * (m - n), m + n)` coefficient matrix for Table 5
(`m ∈ [-4, 4]`, `n ∈ [0, 7]`). -/
theorem wittCutoff_one_zero_table5_coeffs :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ (wittCutoff 1 0 m n * (m - n), m + n))) =
      [ [(0, -4), (-5, -3), (0, -2), (-7, -1), (-8, 0), (0, 1), (-10, 2), (0, 3)],
        [(0, -3), (0, -2), (0, -1), (-6, 0), (0, 1), (0, 2), (0, 3), (0, 4)],
        [(0, -2), (-3, -1), (-4, 0), (-5, 1), (-6, 2), (0, 3), (-8, 4), (-9, 5)],
        [(0, -1), (-2, 0), (0, 1), (-4, 2), (0, 3), (0, 4), (-7, 5), (0, 6)],
        [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)],
        [(0, 1), (0, 2), (0, 3), (-2, 4), (-3, 5), (0, 6), (-5, 7), (0, 8)],
        [(0, 2), (0, 3), (0, 4), (-1, 5), (0, 6), (0, 7), (0, 8), (0, 9)],
        [(0, 3), (2, 4), (1, 5), (0, 6), (-1, 7), (0, 8), (-3, 9), (-4, 10)],
        [(0, 4), (3, 5), (0, 6), (1, 7), (0, 8), (0, 9), (-2, 10), (0, 11)] ] := by
  trans ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map
        (fun n ↦ ((if kZero m + kZero n + 1 = kZero (m + n) then 1 else 0) * (m - n), m + n)))
  · refine List.map_congr_left fun m hm ↦ List.map_congr_left fun n hn ↦ ?_
    have hm' : -4 ≤ m ∧ m ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    have hn' : 0 ≤ n ∧ n ≤ 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; omega
    rw [wittCutoff_one_zero_eq_of_mem ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
  · simp only [kZero, List.map_cons, List.map_nil, zero_add, add_zero, zero_sub, sub_zero,
      sub_self, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, reduceIte,
      one_mul, zero_mul]

/-- Verification of sample commutation relations for $\mathfrak{W}(\mathcal{F}_{0, 0})$
on rows $L_{-4}, \dots, L_4$ and columns $L_0, \dots, L_7$. -/
theorem aperiodicWitt_zero_zero_table4 (R : Type*) [CommRing R] :
    let L := AperiodicWitt.gen R 0 0
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ ⁅L m, L n⁆)) =
      [ [(-4 : ℤ) • L (-4), 0, (-6 : ℤ) • L (-2), 0, 0, (-9 : ℤ) • L 1, 0, (-11 : ℤ) • L 3],
        [(-3 : ℤ) • L (-3), (-4 : ℤ) • L (-2), (-5 : ℤ) • L (-1), 0,
          (-7 : ℤ) • L 1, (-8 : ℤ) • L 2, (-9 : ℤ) • L 3, (-10 : ℤ) • L 4],
        [(-2 : ℤ) • L (-2), 0, 0, 0, 0, (-7 : ℤ) • L 3, 0, 0],
        [-L (-1), 0, (-3 : ℤ) • L 1, 0, (-5 : ℤ) • L 3, (-6 : ℤ) • L 4, 0, (-8 : ℤ) • L 6],
        [0, -L 1, (-2 : ℤ) • L 2, (-3 : ℤ) • L 3,
          (-4 : ℤ) • L 4, (-5 : ℤ) • L 5, (-6 : ℤ) • L 6, (-7 : ℤ) • L 7],
        [L 1, 0, -L 3, 0, 0, (-4 : ℤ) • L 6, 0, (-6 : ℤ) • L 8],
        [(2 : ℤ) • L 2, L 3, 0, 0, (-2 : ℤ) • L 6, (-3 : ℤ) • L 7, (-4 : ℤ) • L 8, (-5 : ℤ) • L 9],
        [(3 : ℤ) • L 3, 0, 0, 0, 0, (-2 : ℤ) • L 8, 0, 0],
        [(4 : ℤ) • L 4, 0, (2 : ℤ) • L 6, 0, 0, -L 9, 0, (-3 : ℤ) • L 11] ] := by
  intro L
  have ht := table_eval_eq R 0 (fun m n ↦ if kZero m + kZero n = kZero (m + n) then 1 else 0)
    fun m hm n hn ↦ wittCutoff_zero_zero_eq_of_mem ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
  rw [show _ = _ from ht]
  simp only [rows4, cols4, kZero, List.map_cons, List.map_nil, zero_add, add_zero, zero_sub,
    sub_zero, sub_self, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, Int.reduceMul,
    reduceIte, zero_zsmul, one_zsmul, neg_one_zsmul, L]

/-- Verification of sample commutation relations for $\mathfrak{W}(\mathcal{F}_{1, 0})$
on rows $L_{-4}, \dots, L_4$ and columns $L_0, \dots, L_7$. -/
theorem aperiodicWitt_one_zero_table5 (R : Type*) [CommRing R] :
    let L := AperiodicWitt.gen R 1 0
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun m ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ).map (fun n ↦ ⁅L m, L n⁆)) =
      [ [0, (-5 : ℤ) • L (-3), 0, (-7 : ℤ) • L (-1), (-8 : ℤ) • L 0, 0, (-10 : ℤ) • L 2, 0],
        [0, 0, 0, (-6 : ℤ) • L 0, 0, 0, 0, 0],
        [0, (-3 : ℤ) • L (-1), (-4 : ℤ) • L 0, (-5 : ℤ) • L 1,
          (-6 : ℤ) • L 2, 0, (-8 : ℤ) • L 4, (-9 : ℤ) • L 5],
        [0, (-2 : ℤ) • L 0, 0, (-4 : ℤ) • L 2, 0, 0, (-7 : ℤ) • L 5, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, (-2 : ℤ) • L 4, (-3 : ℤ) • L 5, 0, (-5 : ℤ) • L 7, 0],
        [0, 0, 0, -L 5, 0, 0, 0, 0],
        [0, (2 : ℤ) • L 4, L 5, 0, -L 7, 0, (-3 : ℤ) • L 9, (-4 : ℤ) • L 10],
        [0, (3 : ℤ) • L 5, 0, L 7, 0, 0, (-2 : ℤ) • L 10, 0] ] := by
  intro L
  have ht := table_eval_eq R 1 (fun m n ↦ if kZero m + kZero n + 1 = kZero (m + n) then 1 else 0)
    fun m hm n hn ↦ wittCutoff_one_zero_eq_of_mem ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩
  rw [show _ = _ from ht]
  simp only [rows4, cols4, kZero, List.map_cons, List.map_nil, zero_add, add_zero, zero_sub,
    sub_zero, sub_self, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, Int.reduceMul,
    reduceIte, zero_zsmul, one_zsmul, neg_one_zsmul, L]

/-- Every basis coordinate of `[L_n, L_m]` in `AperiodicWitt ℝ α β` is an integer and hence not
irrational. -/
theorem exists_int_and_not_irrational_toFinsupp_witt_bracket_gen (α : ℝ) (β n m k : ℤ) :
    (∃ c : ℤ, (⁅AperiodicWitt.gen ℝ α β n, AperiodicWitt.gen ℝ α β m⁆.toFinsupp k : ℝ) = c) ∧
      ¬ Irrational (⁅AperiodicWitt.gen ℝ α β n, AperiodicWitt.gen ℝ α β m⁆.toFinsupp k) := by
  have hint :
      ∃ c : ℤ, (⁅AperiodicWitt.gen ℝ α β n, AperiodicWitt.gen ℝ α β m⁆.toFinsupp k : ℝ) = c := by
    rw [AperiodicWitt.bracket_gen, AperiodicWitt.toFinsupp_zsmul, AperiodicWitt.toFinsupp_gen]
    by_cases hk : n + m = k
    · subst hk; exact ⟨wittCutoff α β n m * (n - m), by simp [zsmul_eq_mul]⟩
    · exact ⟨0, by simp [hk]⟩
  rcases hint with ⟨c, hc⟩
  exact ⟨⟨c, hc⟩, hc ▸ fun h ↦ h ⟨c, by norm_cast⟩⟩

/-- The canonical linear equivalence `quasicrystalLieLinearEquivAperiodicWitt ℝ 1 0` on
`Set.Ioc (-1 + (1 : ℝ) + (0 : ℤ)) ((1 : ℝ) + (0 : ℤ))` (`= Set.Ioc 0 1`) does not preserve the Lie
bracket: `[L_{2+2τ}, L_{2+3τ}] = τ L_{4+5τ}` in `QuasicrystalLie` whereas `[L_2, L_3] = -L_5` in
`AperiodicWitt`. -/
theorem not_map_lie_quasicrystalLieLinearEquivAperiodicWitt :
    ∃ x y : QuasicrystalLie ℝ (Set.Ioc (-1 + (1 : ℝ) + (0 : ℤ)) ((1 : ℝ) + (0 : ℤ))),
      quasicrystalLieLinearEquivAperiodicWitt ℝ 1 0 ⁅x, y⁆ ≠
        ⁅quasicrystalLieLinearEquivAperiodicWitt ℝ 1 0 x,
          quasicrystalLieLinearEquivAperiodicWitt ℝ 1 0 y⁆ := by
  let p2 := fibExplicitEquiv 1 0 2
  let p3 := fibExplicitEquiv 1 0 3
  let p5 := fibExplicitEquiv 1 0 5
  refine ⟨QuasicrystalLie.gen p2, QuasicrystalLie.gen p3, ?_⟩
  have hfl2 : ⌊(2 : ℝ) / Real.goldenRatio⌋ = 1 := by
    simpa using (floor_div_goldenRatio_eq_kZero (m := 2) (by omega)).trans (by decide)
  have hfl3 : ⌊(3 : ℝ) / Real.goldenRatio⌋ = 1 := by
    simpa using (floor_div_goldenRatio_eq_kZero (m := 3) (by omega)).trans (by decide)
  have hfl5 : ⌊(5 : ℝ) / Real.goldenRatio⌋ = 3 := by
    simpa using (floor_div_goldenRatio_eq_kZero (m := 5) (by omega)).trans (by decide)
  have hcut : wittCutoff 1 0 2 3 = 1 := by
    rw [wittCutoff_one_zero_eq_of_mem (by omega) (by omega) (by omega)]; decide
  have hmem : dirichletToReal (dirichletStar (p2.1 + p3.1)) ∈
      Set.Ioc (-1 + (1 : ℝ) + (0 : ℤ)) ((1 : ℝ) + (0 : ℤ)) := by
    rw [map_add, map_add]
    exact (wittCutoff_eq_one_iff 1 0 2 3).mp hcut
  have hp5 : (⟨p2.1 + p3.1, hmem⟩ :
      fibModelSet (Set.Ioc (-1 + (1 : ℝ) + (0 : ℤ)) ((1 : ℝ) + (0 : ℤ)))) = p5 := by
    apply Subtype.ext
    ext
    · simp [p2, p3, p5, hfl2, hfl3, hfl5]
    · simp [p2, p3, p5]
  have hsub : p3.1 - p2.1 = dirichletTau := by
    ext
    · simp [p2, p3, hfl2, hfl3]
    · simp [p2, p3]
  have hbr :
      ⁅QuasicrystalLie.gen (R := ℝ) p2, QuasicrystalLie.gen (R := ℝ) p3⁆ =
        Real.goldenRatio • QuasicrystalLie.gen (R := ℝ) p5 := by
    rw [QuasicrystalLie.bracket_def, quasicrystalLieBracket_def]
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.compr₂_apply,
      LinearEquiv.coe_toLinearMap, QuasicrystalLie.ofFinsuppLinearEquiv_symm_apply,
      QuasicrystalLie.ofFinsuppLinearEquiv_apply, QuasicrystalLie.gen_def,
      Finsupp.basisTableMul_single_one, quasicrystalLieTable_def]
    classical
    split_ifs with h
    · rw [hp5, hsub]
      have halg : algebraMap DirichletInt ℝ dirichletTau = Real.goldenRatio :=
        GoldenRatioExpansion.dirichletToReal_dirichletTau
      rw [halg]
      apply QuasicrystalLie.ext
      change Finsupp.single p5 Real.goldenRatio = Real.goldenRatio • Finsupp.single p5 (1 : ℝ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · exact absurd hmem h
  intro heq
  rw [hbr, map_smul, quasicrystalLieLinearEquivAperiodicWitt_apply_gen,
    quasicrystalLieLinearEquivAperiodicWitt_apply_gen,
    quasicrystalLieLinearEquivAperiodicWitt_apply_gen, AperiodicWitt.bracket_gen, hcut, one_mul,
    show (2 : ℤ) - 3 = -1 by norm_num, show (2 : ℤ) + 3 = 5 by norm_num,
    neg_one_zsmul] at heq
  have hcoord := congrArg (fun u : AperiodicWitt ℝ 1 0 ↦ u.toFinsupp 5) heq
  simp only [AperiodicWitt.toFinsupp_smul, AperiodicWitt.toFinsupp_neg,
    AperiodicWitt.toFinsupp_gen, Finsupp.coe_smul, Finsupp.coe_neg, Pi.smul_apply, Pi.neg_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
  linarith [Real.goldenRatio_pos]

end CounterexampleAndTables

end

end Papers.arxiv_2302_04044
