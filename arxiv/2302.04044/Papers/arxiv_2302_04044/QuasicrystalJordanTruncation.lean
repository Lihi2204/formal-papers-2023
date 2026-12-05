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

public import Papers.arxiv_2302_04044.QuasicrystalJordan

/-!
# Non-Jordan Counterexamples and Finite-Dimensional Truncation for `arXiv:2302.04044`

Formalization of the Section 5 Jordan-identity counterexamples and Section 6 finite-dimensional
consecutive truncation for Daniele Corradetti, David Chester, Raymond Aschheim, and Klee Irwin,
*Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, Sections 5–6).

## Main declarations

- **Section 5 Jordan-identity disproofs**: `not_isCommJordan_explicitQuasicrystalJordan_one_zero`,
  `not_isCommJordan_explicitQuasicrystalJordan_zero_zero`,
  `not_isCommJordan_explicitQuasicrystalJordan_half_zero`,
  `not_isCommJordan_quasicrystalJordan_Ioc_zero_one`.
- **Section 6 truncated algebra**: `TruncatedQuasicrystalJordan.ofFinsupp_def`,
  `TruncatedQuasicrystalJordan.toFinsupp_ofFinsupp`,
  `TruncatedQuasicrystalJordan.ofFinsupp_toFinsupp`,
  `TruncatedQuasicrystalJordan.toFinsupp_injective`,
  `TruncatedQuasicrystalJordan.ofFinsuppEquiv`,
  `TruncatedQuasicrystalJordan.instNontrivial`,
  `TruncatedQuasicrystalJordan.instModuleFinite`, `truncatedJordanTable_symm`,
  `truncatedJordanTable_self`, `TruncatedQuasicrystalJordan.toFinsupp_mul`,
  `TruncatedQuasicrystalJordan.gen_mul_gen`, `TruncatedQuasicrystalJordan.gen_mul_self`,
  `TruncatedQuasicrystalJordan.gen_mul_gen_mul_sq`,
  `not_isCommJordan_truncatedQuasicrystalJordan`,
  `not_forall_isCommJordan_truncatedQuasicrystalJordan`.
- **Section 6 strict all-or-nothing truncated algebra**:
  `StrictTruncatedQuasicrystalJordan.ofFinsupp_def`,
  `StrictTruncatedQuasicrystalJordan.toFinsupp_ofFinsupp`,
  `StrictTruncatedQuasicrystalJordan.ofFinsupp_toFinsupp`,
  `StrictTruncatedQuasicrystalJordan.toFinsupp_injective`,
  `StrictTruncatedQuasicrystalJordan.ofFinsuppEquiv`,
  `StrictTruncatedQuasicrystalJordan.instNontrivial`,
  `StrictTruncatedQuasicrystalJordan.instModuleFinite`, `strictTruncatedJordanTable_symm`,
  `strictTruncatedJordanTable_self`, `StrictTruncatedQuasicrystalJordan.toFinsupp_mul`,
  `StrictTruncatedQuasicrystalJordan.gen_mul_gen`, `StrictTruncatedQuasicrystalJordan.gen_mul_self`,
  `StrictTruncatedQuasicrystalJordan.gen_mul_gen_mul_sq`,
  `not_isCommJordan_strictTruncatedQuasicrystalJordan_neg_one_two`,
  `not_isCommJordan_strictTruncatedQuasicrystalJordan_neg_four_four`,
  `not_forall_isCommJordan_strictTruncatedQuasicrystalJordan`.
- **Non-vacuity witnesses**: `quasicrystalJordan_nonvacuity`,
  `truncatedQuasicrystalJordan_nonvacuity`, `strictTruncatedQuasicrystalJordan_nonvacuity`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2302_04044

public section

section Helpers

private lemma basisTableMul_comm {I R : Type*} [CommRing R] (m : I → I → (I →₀ R))
    (hm : ∀ i j, m i j = m j i) (x y : I →₀ R) :
    Finsupp.basisTableMul m x y = Finsupp.basisTableMul m y x := by
  have hl : Finsupp.basisTableMul m = (Finsupp.basisTableMul m).flip := by
    refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_
    simp [hm i j]
  exact DFunLike.congr_fun (DFunLike.congr_fun hl x) y

private lemma basisTableMul_gen_mul_gen_mul_sq {A : Type*} [NonUnitalNonAssocCommRing A]
    (g y : A) (hg : g * g = g) : (g * y) * (g * g) = g * (y * (g * g)) := by
  rw [hg, mul_comm (g * y) g, mul_comm g y]

private lemma invOf_two_smul_add_self {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (x : M) : (⅟(2 : R)) • (x + x) = x := by
  rw [smul_add, ← add_smul, invOf_two_add_invOf_two, one_smul]

end Helpers

/-!
## Section 5: Disproofs of the General Jordan Identity
-/

section JordanDisproofs

private lemma explicit_witness_not_isCommJordan {α : ℝ} {β : ℤ} (idx : ℤ)
    (hne : (((ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1) *
          ExplicitQuasicrystalJordan.gen 2) *
        ((ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1) *
          (ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1)) :
        ExplicitQuasicrystalJordan ℝ α β).toFinsupp idx ≠
      ((ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1) *
        (ExplicitQuasicrystalJordan.gen 2 *
          ((ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1) *
            (ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1))) :
        ExplicitQuasicrystalJordan ℝ α β).toFinsupp idx) :
    ¬ IsCommJordan (ExplicitQuasicrystalJordan ℝ α β) := fun hj ↦
  hne <| congr_arg (fun z : ExplicitQuasicrystalJordan ℝ α β ↦ z.toFinsupp idx)
    (hj.lmul_comm_rmul_rmul
      (ExplicitQuasicrystalJordan.gen 0 + ExplicitQuasicrystalJordan.gen 1)
      (ExplicitQuasicrystalJordan.gen 2))

private lemma explicit_jordan_witness_zero_shift {α : ℝ} (c : ℤ)
    (h0 : (fibExplicit α 0 0).re = c) (h1 : (fibExplicit α 0 1).re = c)
    (h2 : (fibExplicit α 0 2).re = c + 1) (hm1 : (fibExplicit α 0 (-1)).re = c - 1)
    (hm3 : (fibExplicit α 0 (-3)).re = c - 2) (h4 : (fibExplicit α 0 4).re = c + 2)
    (h5 : (fibExplicit α 0 5).re = c + 3) (hm6 : (fibExplicit α 0 (-6)).re = c - 4)
    (h7 : (fibExplicit α 0 7).re = c + 4) :
    ¬ IsCommJordan (ExplicitQuasicrystalJordan ℝ α 0) := by
  refine explicit_witness_not_isCommJordan 18 ?_
  let g : ℤ → ExplicitQuasicrystalJordan ℝ α 0 := ExplicitQuasicrystalJordan.gen
  have p01 : g 0 * g 1 = (1 / 2 : ℝ) • (g (-1) + g 2) :=
    explicit_mul_eq h0 h1 (by omega) (by omega)
  have p02 : g 0 * g 2 = (1 / 2 : ℝ) • (g (-3) + g 5) :=
    explicit_mul_eq h0 h2 (by omega) (by omega)
  have p12 : g 1 * g 2 = (1 / 2 : ℝ) • (g (-1) + g 4) :=
    explicit_mul_eq h1 h2 (by omega) (by omega)
  have p2m1 : g 2 * g (-1) = (1 / 2 : ℝ) • (g 7 + g (-6)) :=
    explicit_mul_eq h2 hm1 (by omega) (by omega)
  have p20 : g 2 * g 0 = (1 / 2 : ℝ) • (g 5 + g (-3)) := by rw [mul_comm, p02, add_comm]
  have p21 : g 2 * g 1 = (1 / 2 : ℝ) • (g 4 + g (-1)) := by rw [mul_comm, p12, add_comm]
  have haa : (g 0 + g 1) * (g 0 + g 1) = g (-1) + g 0 + g 1 + g 2 := by
    rw [add_mul, mul_add, mul_add, ExplicitQuasicrystalJordan.gen_mul_self,
      ExplicitQuasicrystalJordan.gen_mul_self, mul_comm (g 1) (g 0), p01]; module
  have hab : (g 0 + g 1) * g 2 = (1 / 2 : ℝ) • (g (-3) + g (-1) + g 4 + g 5) := by
    rw [add_mul, p02, p12]; module
  have hbaa : g 2 * ((g 0 + g 1) * (g 0 + g 1)) =
      (1 / 2 : ℝ) • (g (-6) + g (-3) + g (-1) + (2 : ℝ) • g 2 + g 4 + g 5 + g 7) := by
    rw [haa, mul_add, mul_add, mul_add, p2m1, p20, p21, ExplicitQuasicrystalJordan.gen_mul_self]
    module
  change ((g 0 + g 1) * g 2 * ((g 0 + g 1) * (g 0 + g 1))).toFinsupp 18 ≠
    ((g 0 + g 1) * (g 2 * ((g 0 + g 1) * (g 0 + g 1)))).toFinsupp 18
  rw [hbaa, hab, haa]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ExplicitQuasicrystalJordan.gen_mul_gen, explicitJordanLeftIdx_def, explicitJordanRightIdx_def,
    hm6, hm3, hm1, h0, h1, h2, h4, h5, h7, ExplicitQuasicrystalJordan.toFinsupp_add,
    ExplicitQuasicrystalJordan.toFinsupp_smul, ExplicitQuasicrystalJordan.toFinsupp_gen,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]
  ring_nf
  norm_num [invOf_eq_inv, Finsupp.single_apply]

/-- Failure of the general Jordan identity (`IsCommJordan`) for $\mathfrak{J}(\mathcal{F}_{1,0})$
over `ℝ`, witnessed by `a = gen 0 + gen 1` and `b = gen 2` at coordinate `18`. -/
theorem not_isCommJordan_explicitQuasicrystalJordan_one_zero :
    ¬ IsCommJordan (ExplicitQuasicrystalJordan ℝ 1 0) :=
  explicit_jordan_witness_zero_shift 1
    fibExplicit_one_zero_re_values.2.2.2.2.1 fibExplicit_one_zero_re_values.2.2.2.2.2.1
    fibExplicit_one_zero_re_values.2.2.2.2.2.2.1 fibExplicit_one_zero_re_values.2.2.2.1
    fibExplicit_one_zero_re_values.2.1 fibExplicit_one_zero_re_values.2.2.2.2.2.2.2.2
    (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num))

/-- Failure of the general Jordan identity (`IsCommJordan`) for $\mathfrak{J}(\mathcal{F}_{0,0})$
over `ℝ`, witnessed by `a = gen 0 + gen 1` and `b = gen 2` at coordinate `18`. -/
theorem not_isCommJordan_explicitQuasicrystalJordan_zero_zero :
    ¬ IsCommJordan (ExplicitQuasicrystalJordan ℝ 0 0) :=
  explicit_jordan_witness_zero_shift 0
    (re_eq_of_bounds (by norm_num) (by norm_num)) (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num)) (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num)) (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num)) (re_eq_of_bounds (by norm_num) (by norm_num))
    (re_eq_of_bounds (by norm_num) (by norm_num))

/-- Failure of the general Jordan identity (`IsCommJordan`) for
$\mathfrak{J}(\mathcal{F}_{1/2,0})$ over `ℝ`, witnessed by `a = gen 0 + gen 1` and `b = gen 2`
at coordinate `21`. -/
theorem not_isCommJordan_explicitQuasicrystalJordan_half_zero :
    ¬ IsCommJordan (ExplicitQuasicrystalJordan ℝ (1 / 2) 0) := by
  refine explicit_witness_not_isCommJordan 21 ?_
  have hm8 : (fibExplicit (1 / 2) 0 (-8)).re = -5 := re_eq_of_bounds (by norm_num) (by norm_num)
  have hm3 : (fibExplicit (1 / 2) 0 (-3)).re = -2 := re_eq_of_bounds (by norm_num) (by norm_num)
  have hm2 : (fibExplicit (1 / 2) 0 (-2)).re = -1 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h0 : (fibExplicit (1 / 2) 0 0).re = 0 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h1 : (fibExplicit (1 / 2) 0 1).re = 1 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h2 : (fibExplicit (1 / 2) 0 2).re = 1 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h3 : (fibExplicit (1 / 2) 0 3).re = 2 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h5 : (fibExplicit (1 / 2) 0 5).re = 3 := re_eq_of_bounds (by norm_num) (by norm_num)
  have h8 : (fibExplicit (1 / 2) 0 8).re = 5 := re_eq_of_bounds (by norm_num) (by norm_num)
  let g : ℤ → ExplicitQuasicrystalJordan ℝ (1 / 2) 0 := ExplicitQuasicrystalJordan.gen
  have p01 : g 0 * g 1 = (1 / 2 : ℝ) • (g (-2) + g 3) := explicit_mul_eq h0 h1 rfl rfl
  have p02 : g 0 * g 2 = (1 / 2 : ℝ) • (g (-3) + g 5) := explicit_mul_eq h0 h2 rfl rfl
  have p12 : g 1 * g 2 = (1 / 2 : ℝ) • (g 0 + g 3) := explicit_mul_eq h1 h2 rfl rfl
  have p2m2 : g 2 * g (-2) = (1 / 2 : ℝ) • (g 8 + g (-8)) := explicit_mul_eq h2 hm2 rfl rfl
  have p20 : g 2 * g 0 = (1 / 2 : ℝ) • (g 5 + g (-3)) := by rw [mul_comm, p02, add_comm]
  have p21 : g 2 * g 1 = (1 / 2 : ℝ) • (g 3 + g 0) := by rw [mul_comm, p12, add_comm]
  have p23 : g 2 * g 3 = (1 / 2 : ℝ) • (g 0 + g 5) := explicit_mul_eq h2 h3 rfl rfl
  have haa : (g 0 + g 1) * (g 0 + g 1) = g (-2) + g 0 + g 1 + g 3 := by
    rw [add_mul, mul_add, mul_add, ExplicitQuasicrystalJordan.gen_mul_self,
      ExplicitQuasicrystalJordan.gen_mul_self, mul_comm (g 1) (g 0), p01]; module
  have hab : (g 0 + g 1) * g 2 = (1 / 2 : ℝ) • (g (-3) + g 0 + g 3 + g 5) := by
    rw [add_mul, p02, p12]; module
  have hbaa : g 2 * ((g 0 + g 1) * (g 0 + g 1)) =
      (1 / 2 : ℝ) • (g (-8) + g (-3) + (2 : ℝ) • g 0 + g 3 + (2 : ℝ) • g 5 + g 8) := by
    rw [haa, mul_add, mul_add, mul_add, p2m2, p20, p21, p23]; module
  change ((g 0 + g 1) * g 2 * ((g 0 + g 1) * (g 0 + g 1))).toFinsupp 21 ≠
    ((g 0 + g 1) * (g 2 * ((g 0 + g 1) * (g 0 + g 1)))).toFinsupp 21
  rw [hbaa, hab, haa]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    ExplicitQuasicrystalJordan.gen_mul_gen, explicitJordanLeftIdx_def, explicitJordanRightIdx_def,
    hm8, hm3, hm2, h0, h1, h3, h5, h8, ExplicitQuasicrystalJordan.toFinsupp_add,
    ExplicitQuasicrystalJordan.toFinsupp_smul, ExplicitQuasicrystalJordan.toFinsupp_gen,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]
  norm_num [invOf_eq_inv, Finsupp.single_apply]

/-- Failure of the general Jordan identity (`IsCommJordan`) for
$\mathfrak{J}(\mathcal{F}((0,1]))$ over `ℝ`, transferred from
`not_isCommJordan_explicitQuasicrystalJordan_one_zero`. -/
theorem not_isCommJordan_quasicrystalJordan_Ioc_zero_one :
    ¬ IsCommJordan (QuasicrystalJordan ℝ (convex_Ioc (0 : ℝ) 1)) := by
  have hmain : ∀ {Ω : Set ℝ} (hΩ : Convex ℝ Ω),
      Ω = Set.Ioc (-1 + (1 : ℝ) + ((0 : ℤ) : ℝ)) ((1 : ℝ) + ((0 : ℤ) : ℝ)) →
      ¬ IsCommJordan (QuasicrystalJordan ℝ hΩ) := by
    rintro Ω hΩ rfl hj
    apply not_isCommJordan_explicitQuasicrystalJordan_one_zero
    refine ⟨fun a b ↦ ?_⟩
    simpa [map_mul] using congr_arg (quasicrystalJordanToExplicitHom ℝ 1 0)
      (hj.lmul_comm_rmul_rmul (explicitToQuasicrystalJordanHom ℝ 1 0 a)
        (explicitToQuasicrystalJordanHom ℝ 1 0 b))
  exact hmain (convex_Ioc 0 1) (by norm_num)

end JordanDisproofs

/-!
## Section 6: Finite-Dimensional Truncated Algebra
-/

namespace TruncatedQuasicrystalJordan

section Linear
variable {R : Type*} {lo hi : ℤ}

/-- Definitional unfolding of `TruncatedQuasicrystalJordan.ofFinsupp`. -/
theorem ofFinsupp_def [Zero R] (f : Set.Icc lo hi →₀ R) :
    (ofFinsupp f : TruncatedQuasicrystalJordan R lo hi) = ⟨f⟩ :=
  rfl

/-- Applying `toFinsupp` after `ofFinsupp` recovers the coordinate vector. -/
@[simp] theorem toFinsupp_ofFinsupp [Zero R] (f : Set.Icc lo hi →₀ R) :
    (ofFinsupp f : TruncatedQuasicrystalJordan R lo hi).toFinsupp = f :=
  rfl

/-- Applying `ofFinsupp` after `toFinsupp` recovers the element. -/
@[simp] theorem ofFinsupp_toFinsupp [Zero R] (x : TruncatedQuasicrystalJordan R lo hi) :
    ofFinsupp x.toFinsupp = x :=
  rfl

/-- `TruncatedQuasicrystalJordan.toFinsupp` is injective. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective
      (toFinsupp : TruncatedQuasicrystalJordan R lo hi → Set.Icc lo hi →₀ R) :=
  fun _ _ h ↦ TruncatedQuasicrystalJordan.ext h

variable (R lo hi) in
/-- Equivalence between `Set.Icc lo hi →₀ R` and `TruncatedQuasicrystalJordan R lo hi`. -/
@[expose] def ofFinsuppEquiv [Zero R] :
    (Set.Icc lo hi →₀ R) ≃ TruncatedQuasicrystalJordan R lo hi :=
  ⟨ofFinsupp, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward application of `TruncatedQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_apply [Zero R] (f : Set.Icc lo hi →₀ R) :
    ofFinsuppEquiv R lo hi f = ofFinsupp f :=
  rfl

/-- Inverse application of `TruncatedQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_symm_apply [Zero R]
    (x : TruncatedQuasicrystalJordan R lo hi) :
    (ofFinsuppEquiv R lo hi).symm x = x.toFinsupp :=
  rfl

/-- `TruncatedQuasicrystalJordan R lo hi` is nontrivial when `R` is nontrivial and
`Set.Icc lo hi` is nonempty. -/
instance instNontrivial [Zero R] [Nontrivial R] [Nonempty (Set.Icc lo hi)] :
    Nontrivial (TruncatedQuasicrystalJordan R lo hi) :=
  (ofFinsuppEquiv R lo hi).injective.nontrivial

/-- Coordinate vector of `0 : TruncatedQuasicrystalJordan R lo hi` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero [Zero R] :
    (0 : TruncatedQuasicrystalJordan R lo hi).toFinsupp = 0 :=
  rfl

/-- Wrapping `0` yields `0 : TruncatedQuasicrystalJordan R lo hi`. -/
@[simp, grind =] theorem ofFinsupp_zero [Zero R] :
    (ofFinsupp 0 : TruncatedQuasicrystalJordan R lo hi) = 0 :=
  rfl

/-- Coordinate vector of `x + y`. -/
@[simp, grind =] theorem toFinsupp_add [AddCommGroup R]
    (x y : TruncatedQuasicrystalJordan R lo hi) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  rfl

/-- Coordinate vector of `-x`. -/
@[simp, grind =] theorem toFinsupp_neg [AddCommGroup R]
    (x : TruncatedQuasicrystalJordan R lo hi) :
    (-x).toFinsupp = -x.toFinsupp :=
  rfl

/-- Coordinate vector of `x - y`. -/
@[simp, grind =] theorem toFinsupp_sub [AddCommGroup R]
    (x y : TruncatedQuasicrystalJordan R lo hi) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  rfl

/-- Coordinate vector of `c • x`. -/
@[simp, grind =] theorem toFinsupp_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    (x : TruncatedQuasicrystalJordan R lo hi) : (c • x).toFinsupp = c • x.toFinsupp :=
  rfl

/-- `TruncatedQuasicrystalJordan R lo hi` is a finite $R$-module for all `lo, hi : ℤ`. -/
instance instModuleFinite [Ring R] : Module.Finite R (TruncatedQuasicrystalJordan R lo hi) := by
  have : Finite (Set.Icc lo hi) := Set.finite_Icc lo hi
  exact Module.Finite.equiv (ofFinsuppLinearEquiv R lo hi)

/-- Coordinate vector of `TruncatedQuasicrystalJordan.gen x`. -/
@[simp, grind =] theorem toFinsupp_gen [Zero R] [One R] (x : Set.Icc lo hi) :
    (gen x : TruncatedQuasicrystalJordan R lo hi).toFinsupp = Finsupp.single x 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]

end Linear
end TruncatedQuasicrystalJordan

/-- Symmetry of `truncatedJordanTable` in its basis indices. -/
theorem truncatedJordanTable_symm (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) :
    truncatedJordanTable R lo hi x y = truncatedJordanTable R lo hi y x := by
  rw [truncatedJordanTable_def, truncatedJordanTable_def]
  simp only [explicitJordanRightIdx_def]
  by_cases h1 : explicitJordanLeftIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi <;>
    by_cases h2 : explicitJordanLeftIdx 1 0 y.1 x.1 ∈ Set.Icc lo hi
  · simp only [h1, h2, ↓reduceDIte]; rw [add_comm]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Diagonal entries of `truncatedJordanTable` evaluate to `Finsupp.single x 1`. -/
@[simp, grind =] theorem truncatedJordanTable_self (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x : Set.Icc lo hi) : truncatedJordanTable R lo hi x x = Finsupp.single x 1 := by
  rw [truncatedJordanTable_def]
  simp only [explicitJordanLeftIdx_self, explicitJordanRightIdx_self, x.2, ↓reduceDIte]
  exact invOf_two_smul_add_self _

namespace TruncatedQuasicrystalJordan
section Algebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)] {lo hi : ℤ}

/-- Coordinate vector of `x * y` via `Finsupp.basisTableMul`. -/
@[simp, grind =] theorem toFinsupp_mul (x y : TruncatedQuasicrystalJordan R lo hi) :
    (x * y).toFinsupp =
      Finsupp.basisTableMul (truncatedJordanTable R lo hi) x.toFinsupp y.toFinsupp := by
  rw [mul_def, toFinsupp_ofFinsupp]

/-- Commutative non-unital non-associative ring instance on `TruncatedQuasicrystalJordan`. -/
noncomputable instance : NonUnitalNonAssocCommRing (TruncatedQuasicrystalJordan R lo hi) where
  left_distrib x y z := by ext1; simp [map_add]
  right_distrib x y z := by ext1; simp [map_add]
  zero_mul x := by ext1; simp
  mul_zero x := by ext1; simp
  mul_comm x y := by
    ext1; exact basisTableMul_comm _ (truncatedJordanTable_symm R lo hi) x.toFinsupp y.toFinsupp

/-- Left scalar compatibility `SMulCommClass` for `TruncatedQuasicrystalJordan R lo hi`. -/
instance : SMulCommClass R (TruncatedQuasicrystalJordan R lo hi)
    (TruncatedQuasicrystalJordan R lo hi) where
  smul_comm c x y := by ext1; simp

/-- Scalar associativity `IsScalarTower` for `TruncatedQuasicrystalJordan R lo hi`. -/
instance : IsScalarTower R (TruncatedQuasicrystalJordan R lo hi)
    (TruncatedQuasicrystalJordan R lo hi) where
  smul_assoc c x y := by ext1; simp

/-- Basis multiplication formula for `TruncatedQuasicrystalJordan R lo hi`. -/
theorem gen_mul_gen (x y : Set.Icc lo hi) :
    (gen x : TruncatedQuasicrystalJordan R lo hi) * gen y =
      ofFinsupp (truncatedJordanTable R lo hi x y) := by
  ext1; simp

/-- Every basis element `TruncatedQuasicrystalJordan.gen x` is idempotent. -/
@[simp, grind =] theorem gen_mul_self (x : Set.Icc lo hi) :
    (gen x : TruncatedQuasicrystalJordan R lo hi) * gen x = gen x := by
  ext1; simp [gen_def]

/-- Every basis element `TruncatedQuasicrystalJordan.gen x` satisfies the Jordan identity against
any element `y`. -/
theorem gen_mul_gen_mul_sq (x : Set.Icc lo hi) (y : TruncatedQuasicrystalJordan R lo hi) :
    (gen x * y) * (gen x * gen x) = gen x * (y * (gen x * gen x)) :=
  basisTableMul_gen_mul_gen_mul_sq (gen x) y (gen_mul_self x)

end Algebra
end TruncatedQuasicrystalJordan

private lemma truncated_mul_eq_zero {x y : Set.Icc (-1 : ℤ) 1}
    (hp : explicitJordanLeftIdx 1 0 x.1 y.1 ∉ Set.Icc (-1 : ℤ) 1)
    (hq : explicitJordanRightIdx 1 0 x.1 y.1 ∉ Set.Icc (-1 : ℤ) 1) :
    (TruncatedQuasicrystalJordan.gen x : TruncatedQuasicrystalJordan ℝ (-1) 1) *
      TruncatedQuasicrystalJordan.gen y = 0 := by
  rw [TruncatedQuasicrystalJordan.gen_mul_gen, truncatedJordanTable_def,
    dite_eq_right_of_eq_false (eq_false hp), dite_eq_right_of_eq_false (eq_false hq),
    add_zero, smul_zero, TruncatedQuasicrystalJordan.ofFinsupp_zero]

/-- Failure of `IsCommJordan` on `TruncatedQuasicrystalJordan ℝ (-1) 1`, witnessed by
`a = gen 0 + gen 1` and `b = gen 0`. -/
theorem not_isCommJordan_truncatedQuasicrystalJordan :
    ¬ IsCommJordan (TruncatedQuasicrystalJordan ℝ (-1) 1) := by
  intro hj
  let gm1 : TruncatedQuasicrystalJordan ℝ (-1) 1 := TruncatedQuasicrystalJordan.gen ⟨-1, by decide⟩
  let g0 : TruncatedQuasicrystalJordan ℝ (-1) 1 := TruncatedQuasicrystalJordan.gen ⟨0, by decide⟩
  let g1 : TruncatedQuasicrystalJordan ℝ (-1) 1 := TruncatedQuasicrystalJordan.gen ⟨1, by decide⟩
  have hm1 : (fibExplicit 1 0 (-1)).re = 0 := fibExplicit_one_zero_re_values.2.2.2.1
  have h0 : (fibExplicit 1 0 0).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.1
  have h1 : (fibExplicit 1 0 1).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.2.1
  have hm1_0 : gm1 * g0 = 0 := truncated_mul_eq_zero
    (by simp only [explicitJordanLeftIdx_def, hm1, h0]; decide)
    (by simp only [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h0, hm1]; decide)
  have hm1_1 : gm1 * g1 = 0 := truncated_mul_eq_zero
    (by simp only [explicitJordanLeftIdx_def, hm1, h1]; decide)
    (by simp only [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h1, hm1]; decide)
  have h0_1 : g0 * g1 = (1 / 2 : ℝ) • gm1 := by
    rw [TruncatedQuasicrystalJordan.gen_mul_gen, truncatedJordanTable_def]
    have hp : explicitJordanLeftIdx 1 0 0 1 = -1 := by
      rw [explicitJordanLeftIdx_def, h0, h1]; norm_num
    have hpm : explicitJordanLeftIdx 1 0 0 1 ∈ Set.Icc (-1 : ℤ) 1 := by rw [hp]; decide
    have hqn : explicitJordanRightIdx 1 0 0 1 ∉ Set.Icc (-1 : ℤ) 1 := by
      rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, h1, h0]; decide
    rw [dite_eq_left_of_eq_true (eq_true hpm), dite_eq_right_of_eq_false (eq_false hqn), add_zero]
    ext ⟨k, hk⟩; simp [gm1, hp, invOf_eq_inv]
  have h0_m1 : g0 * gm1 = 0 := mul_comm g0 gm1 ▸ hm1_0
  have h1_m1 : g1 * gm1 = 0 := mul_comm g1 gm1 ▸ hm1_1
  have h1_0 : g1 * g0 = (1 / 2 : ℝ) • gm1 := mul_comm g1 g0 ▸ h0_1
  have hm1_m1 : gm1 * gm1 = gm1 := TruncatedQuasicrystalJordan.gen_mul_self _
  have h0_0 : g0 * g0 = g0 := TruncatedQuasicrystalJordan.gen_mul_self _
  have h1_1 : g1 * g1 = g1 := TruncatedQuasicrystalJordan.gen_mul_self _
  have h := congr_arg
    (fun z : TruncatedQuasicrystalJordan ℝ (-1) 1 ↦ z.toFinsupp ⟨-1, by decide⟩)
    (hj.lmul_comm_rmul_rmul (g0 + g1) g0)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h0_0, h1_1, hm1_m1,
    h0_1, h1_0, h0_m1, hm1_0, h1_m1, hm1_1, zero_add, add_zero] at h
  simp only [gm1, g0, TruncatedQuasicrystalJordan.toFinsupp_add,
    TruncatedQuasicrystalJordan.toFinsupp_smul, TruncatedQuasicrystalJordan.toFinsupp_gen,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply] at h
  norm_num at h

/-- Failure of `IsCommJordan` across all nonempty integer intervals `[lo, hi]` for
`TruncatedQuasicrystalJordan ℝ lo hi`, witnessed at `lo = -1, hi = 1`. -/
theorem not_forall_isCommJordan_truncatedQuasicrystalJordan :
    ¬ ∀ lo hi : ℤ, lo ≤ hi → IsCommJordan (TruncatedQuasicrystalJordan ℝ lo hi) :=
  fun h ↦ not_isCommJordan_truncatedQuasicrystalJordan (h (-1) 1 (by decide))

/-!
## Section 6 (All-or-Nothing): Strict Finite-Dimensional Truncated Algebra
-/

namespace StrictTruncatedQuasicrystalJordan

section Linear
variable {R : Type*} {lo hi : ℤ}

/-- Definitional unfolding of `StrictTruncatedQuasicrystalJordan.ofFinsupp`. -/
theorem ofFinsupp_def [Zero R] (f : Set.Icc lo hi →₀ R) :
    (ofFinsupp f : StrictTruncatedQuasicrystalJordan R lo hi) = ⟨f⟩ := rfl

/-- Applying `toFinsupp` after `ofFinsupp` recovers the coordinate vector. -/
@[simp] theorem toFinsupp_ofFinsupp [Zero R] (f : Set.Icc lo hi →₀ R) :
    (ofFinsupp f : StrictTruncatedQuasicrystalJordan R lo hi).toFinsupp = f := rfl

/-- Applying `ofFinsupp` after `toFinsupp` recovers the element. -/
@[simp] theorem ofFinsupp_toFinsupp [Zero R] (x : StrictTruncatedQuasicrystalJordan R lo hi) :
    ofFinsupp x.toFinsupp = x := rfl

/-- `StrictTruncatedQuasicrystalJordan.toFinsupp` is injective. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective
      (toFinsupp : StrictTruncatedQuasicrystalJordan R lo hi → Set.Icc lo hi →₀ R) :=
  fun _ _ h ↦ StrictTruncatedQuasicrystalJordan.ext h

variable (R lo hi) in
/-- Equivalence between `Set.Icc lo hi →₀ R` and
`StrictTruncatedQuasicrystalJordan R lo hi`. -/
@[expose] def ofFinsuppEquiv [Zero R] :
    (Set.Icc lo hi →₀ R) ≃ StrictTruncatedQuasicrystalJordan R lo hi :=
  ⟨ofFinsupp, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward application of `StrictTruncatedQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_apply [Zero R] (f : Set.Icc lo hi →₀ R) :
    ofFinsuppEquiv R lo hi f = ofFinsupp f := rfl

/-- Inverse application of `StrictTruncatedQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_symm_apply [Zero R]
    (x : StrictTruncatedQuasicrystalJordan R lo hi) :
    (ofFinsuppEquiv R lo hi).symm x = x.toFinsupp := rfl

/-- `StrictTruncatedQuasicrystalJordan R lo hi` is nontrivial when `R` is nontrivial and
`Set.Icc lo hi` is nonempty. -/
instance instNontrivial [Zero R] [Nontrivial R] [Nonempty (Set.Icc lo hi)] :
    Nontrivial (StrictTruncatedQuasicrystalJordan R lo hi) :=
  (ofFinsuppEquiv R lo hi).injective.nontrivial

/-- Coordinate vector of `0 : StrictTruncatedQuasicrystalJordan R lo hi` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero [Zero R] :
    (0 : StrictTruncatedQuasicrystalJordan R lo hi).toFinsupp = 0 := rfl

/-- Wrapping `0` yields `0 : StrictTruncatedQuasicrystalJordan R lo hi`. -/
@[simp, grind =] theorem ofFinsupp_zero [Zero R] :
    (ofFinsupp 0 : StrictTruncatedQuasicrystalJordan R lo hi) = 0 := rfl

/-- Coordinate vector of `x + y`. -/
@[simp, grind =] theorem toFinsupp_add [AddCommGroup R]
    (x y : StrictTruncatedQuasicrystalJordan R lo hi) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Coordinate vector of `-x`. -/
@[simp, grind =] theorem toFinsupp_neg [AddCommGroup R]
    (x : StrictTruncatedQuasicrystalJordan R lo hi) : (-x).toFinsupp = -x.toFinsupp := rfl

/-- Coordinate vector of `x - y`. -/
@[simp, grind =] theorem toFinsupp_sub [AddCommGroup R]
    (x y : StrictTruncatedQuasicrystalJordan R lo hi) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- Coordinate vector of `c • x`. -/
@[simp, grind =] theorem toFinsupp_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    (x : StrictTruncatedQuasicrystalJordan R lo hi) : (c • x).toFinsupp = c • x.toFinsupp := rfl

/-- `StrictTruncatedQuasicrystalJordan R lo hi` is a finite $R$-module for all `lo, hi : ℤ`. -/
instance instModuleFinite [Ring R] :
    Module.Finite R (StrictTruncatedQuasicrystalJordan R lo hi) := by
  have : Finite (Set.Icc lo hi) := Set.finite_Icc lo hi
  exact Module.Finite.equiv (ofFinsuppLinearEquiv R lo hi)

/-- Coordinate vector of `StrictTruncatedQuasicrystalJordan.gen x`. -/
@[simp, grind =] theorem toFinsupp_gen [Zero R] [One R] (x : Set.Icc lo hi) :
    (gen x : StrictTruncatedQuasicrystalJordan R lo hi).toFinsupp = Finsupp.single x 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]

end Linear
end StrictTruncatedQuasicrystalJordan

/-- Symmetry of `strictTruncatedJordanTable` in its basis indices. -/
theorem strictTruncatedJordanTable_symm (R : Type*) [CommRing R] [Invertible (2 : R)]
    (lo hi : ℤ) (x y : Set.Icc lo hi) :
    strictTruncatedJordanTable R lo hi x y = strictTruncatedJordanTable R lo hi y x := by
  rw [strictTruncatedJordanTable_def, strictTruncatedJordanTable_def]
  simp only [explicitJordanRightIdx_def]
  by_cases h1 : explicitJordanLeftIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi <;>
    by_cases h2 : explicitJordanLeftIdx 1 0 y.1 x.1 ∈ Set.Icc lo hi
  · simp only [h1, h2, ↓reduceDIte]; rw [add_comm]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Diagonal entries of `strictTruncatedJordanTable` evaluate to `Finsupp.single x 1`. -/
@[simp, grind =] theorem strictTruncatedJordanTable_self (R : Type*) [CommRing R]
    [Invertible (2 : R)] (lo hi : ℤ) (x : Set.Icc lo hi) :
    strictTruncatedJordanTable R lo hi x x = Finsupp.single x 1 := by
  rw [strictTruncatedJordanTable_def]
  simp only [explicitJordanLeftIdx_self, explicitJordanRightIdx_self, x.2, ↓reduceDIte]
  exact invOf_two_smul_add_self _

namespace StrictTruncatedQuasicrystalJordan
section Algebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)] {lo hi : ℤ}

/-- Coordinate vector of `x * y` via `Finsupp.basisTableMul`. -/
@[simp, grind =] theorem toFinsupp_mul (x y : StrictTruncatedQuasicrystalJordan R lo hi) :
    (x * y).toFinsupp =
      Finsupp.basisTableMul (strictTruncatedJordanTable R lo hi) x.toFinsupp y.toFinsupp := by
  rw [mul_def, toFinsupp_ofFinsupp]

/-- Commutative non-unital non-associative ring instance on
`StrictTruncatedQuasicrystalJordan`. -/
noncomputable instance :
    NonUnitalNonAssocCommRing (StrictTruncatedQuasicrystalJordan R lo hi) where
  left_distrib x y z := by ext1; simp [map_add]
  right_distrib x y z := by ext1; simp [map_add]
  zero_mul x := by ext1; simp
  mul_zero x := by ext1; simp
  mul_comm x y := by
    ext1
    exact basisTableMul_comm _ (strictTruncatedJordanTable_symm R lo hi) x.toFinsupp y.toFinsupp

/-- Left scalar compatibility `SMulCommClass` for
`StrictTruncatedQuasicrystalJordan R lo hi`. -/
instance : SMulCommClass R (StrictTruncatedQuasicrystalJordan R lo hi)
    (StrictTruncatedQuasicrystalJordan R lo hi) where
  smul_comm c x y := by ext1; simp

/-- Scalar associativity `IsScalarTower` for `StrictTruncatedQuasicrystalJordan R lo hi`. -/
instance : IsScalarTower R (StrictTruncatedQuasicrystalJordan R lo hi)
    (StrictTruncatedQuasicrystalJordan R lo hi) where
  smul_assoc c x y := by ext1; simp

/-- Basis multiplication formula for `StrictTruncatedQuasicrystalJordan R lo hi`. -/
theorem gen_mul_gen (x y : Set.Icc lo hi) :
    (gen x : StrictTruncatedQuasicrystalJordan R lo hi) * gen y =
      ofFinsupp (strictTruncatedJordanTable R lo hi x y) := by
  ext1; simp

/-- Every basis element `StrictTruncatedQuasicrystalJordan.gen x` is idempotent. -/
@[simp, grind =] theorem gen_mul_self (x : Set.Icc lo hi) :
    (gen x : StrictTruncatedQuasicrystalJordan R lo hi) * gen x = gen x := by
  ext1; simp [gen_def]

/-- Every basis element `StrictTruncatedQuasicrystalJordan.gen x` satisfies the Jordan identity
against any element `y`. -/
theorem gen_mul_gen_mul_sq (x : Set.Icc lo hi)
    (y : StrictTruncatedQuasicrystalJordan R lo hi) :
    (gen x * y) * (gen x * gen x) = gen x * (y * (gen x * gen x)) :=
  basisTableMul_gen_mul_gen_mul_sq (gen x) y (gen_mul_self x)

end Algebra
end StrictTruncatedQuasicrystalJordan

private lemma strict_mul_eq_zero {lo hi : ℤ} {x y : Set.Icc lo hi} {x' y' : ℤ}
    (hx : (fibExplicit 1 0 x.1).re = x') (hy : (fibExplicit 1 0 y.1).re = y')
    (h : x' - y' + 2 * x.1 - y.1 ∉ Set.Icc lo hi ∨ y' - x' + 2 * y.1 - x.1 ∉ Set.Icc lo hi) :
    (StrictTruncatedQuasicrystalJordan.gen x : StrictTruncatedQuasicrystalJordan ℝ lo hi) *
      StrictTruncatedQuasicrystalJordan.gen y = 0 := by
  have hp' : explicitJordanLeftIdx 1 0 x.1 y.1 = x' - y' + 2 * x.1 - y.1 := by
    rw [explicitJordanLeftIdx_def, hx, hy]
  have hq' : explicitJordanRightIdx 1 0 x.1 y.1 = y' - x' + 2 * y.1 - x.1 := by
    rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, hy, hx]
  rw [StrictTruncatedQuasicrystalJordan.gen_mul_gen, strictTruncatedJordanTable_def]
  rcases h with hp | hq
  · have hnot : explicitJordanLeftIdx 1 0 x.1 y.1 ∉ Set.Icc lo hi := hp' ▸ hp
    simp [hnot]
  · have hnot : explicitJordanRightIdx 1 0 x.1 y.1 ∉ Set.Icc lo hi := hq' ▸ hq
    simp [hnot]

private lemma strict_mul_eq_half {lo hi : ℤ} {x y p q : Set.Icc lo hi} {x' y' : ℤ}
    (hx : (fibExplicit 1 0 x.1).re = x') (hy : (fibExplicit 1 0 y.1).re = y')
    (hp : x' - y' + 2 * x.1 - y.1 = p.1) (hq : y' - x' + 2 * y.1 - x.1 = q.1) :
    (StrictTruncatedQuasicrystalJordan.gen x : StrictTruncatedQuasicrystalJordan ℝ lo hi) *
      StrictTruncatedQuasicrystalJordan.gen y =
        (1 / 2 : ℝ) • (StrictTruncatedQuasicrystalJordan.gen p +
          StrictTruncatedQuasicrystalJordan.gen q) := by
  have hp' : explicitJordanLeftIdx 1 0 x.1 y.1 = p.1 := by
    rw [explicitJordanLeftIdx_def, hx, hy, hp]
  have hq' : explicitJordanRightIdx 1 0 x.1 y.1 = q.1 := by
    rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_def, hy, hx, hq]
  have hpm : explicitJordanLeftIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi := hp' ▸ p.2
  have hqm : explicitJordanRightIdx 1 0 x.1 y.1 ∈ Set.Icc lo hi := hq' ▸ q.2
  have hpe : (⟨explicitJordanLeftIdx 1 0 x.1 y.1, hpm⟩ : Set.Icc lo hi) = p := Subtype.ext hp'
  have hqe : (⟨explicitJordanRightIdx 1 0 x.1 y.1, hqm⟩ : Set.Icc lo hi) = q := Subtype.ext hq'
  rw [StrictTruncatedQuasicrystalJordan.gen_mul_gen, strictTruncatedJordanTable_def,
    dite_eq_left_of_eq_true (eq_true hpm), dite_eq_left_of_eq_true (eq_true hqm), hpe, hqe]
  ext1; simp [StrictTruncatedQuasicrystalJordan.gen_def, invOf_eq_inv]

/-- Failure of `IsCommJordan` on `StrictTruncatedQuasicrystalJordan ℝ (-1) 2`, witnessed by
`a = gen 0 + gen 1` and `b = gen 0` at coordinate `-1` (where LHS is `1` and RHS is `1 / 2`). -/
theorem not_isCommJordan_strictTruncatedQuasicrystalJordan_neg_one_two :
    ¬ IsCommJordan (StrictTruncatedQuasicrystalJordan ℝ (-1) 2) := by
  intro hj
  let g : Set.Icc (-1 : ℤ) 2 → StrictTruncatedQuasicrystalJordan ℝ (-1) 2 :=
    StrictTruncatedQuasicrystalJordan.gen
  let gm1 := g ⟨-1, by decide⟩; let g0 := g ⟨0, by decide⟩
  let g1 := g ⟨1, by decide⟩; let g2 := g ⟨2, by decide⟩
  have hm1 : (fibExplicit 1 0 (-1)).re = 0 := fibExplicit_one_zero_re_values.2.2.2.1
  have h0 : (fibExplicit 1 0 0).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.1
  have h1 : (fibExplicit 1 0 1).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.2.1
  have h2 : (fibExplicit 1 0 2).re = 2 := fibExplicit_one_zero_re_values.2.2.2.2.2.2.1
  have hm1_0 : gm1 * g0 = 0 := strict_mul_eq_zero hm1 h0 (Or.inl (by decide))
  have hm1_1 : gm1 * g1 = 0 := strict_mul_eq_zero hm1 h1 (Or.inl (by decide))
  have hm1_2 : gm1 * g2 = 0 := strict_mul_eq_zero hm1 h2 (Or.inl (by decide))
  have h0_2 : g0 * g2 = 0 := strict_mul_eq_zero h0 h2 (Or.inl (by decide))
  have h1_2 : g1 * g2 = 0 := strict_mul_eq_zero h1 h2 (Or.inr (by decide))
  have h0_1 : g0 * g1 = (1 / 2 : ℝ) • (gm1 + g2) :=
    strict_mul_eq_half h0 h1 (by norm_num) (by norm_num)
  have h0_m1 : g0 * gm1 = 0 := mul_comm g0 gm1 ▸ hm1_0
  have h1_m1 : g1 * gm1 = 0 := mul_comm g1 gm1 ▸ hm1_1
  have h2_m1 : g2 * gm1 = 0 := mul_comm g2 gm1 ▸ hm1_2
  have h2_0 : g2 * g0 = 0 := mul_comm g2 g0 ▸ h0_2
  have h2_1 : g2 * g1 = 0 := mul_comm g2 g1 ▸ h1_2
  have h1_0 : g1 * g0 = (1 / 2 : ℝ) • (gm1 + g2) := mul_comm g1 g0 ▸ h0_1
  have hm1_m1 : gm1 * gm1 = gm1 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have h0_0 : g0 * g0 = g0 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have h1_1 : g1 * g1 = g1 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have h2_2 : g2 * g2 = g2 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have h := congr_arg
    (fun z : StrictTruncatedQuasicrystalJordan ℝ (-1) 2 ↦ z.toFinsupp ⟨-1, by decide⟩)
    (hj.lmul_comm_rmul_rmul (g0 + g1) g0)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hm1_m1, h0_0, h1_1, h2_2,
    h0_1, h1_0, hm1_0, h0_m1, hm1_1, h1_m1, hm1_2, h2_m1, h0_2, h2_0, h1_2, h2_1,
    zero_add, add_zero, smul_zero] at h
  simp only [gm1, g0, g2, g, StrictTruncatedQuasicrystalJordan.toFinsupp_add,
    StrictTruncatedQuasicrystalJordan.toFinsupp_smul,
    StrictTruncatedQuasicrystalJordan.toFinsupp_gen,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Subtype.mk.injEq] at h
  norm_num at h

/-- Failure of `IsCommJordan` on `StrictTruncatedQuasicrystalJordan ℝ (-4) 4`, witnessed by
`a = gen (-3) + gen (-2)` and `b = gen (-3)` at coordinate `-1` (where LHS is `1` and RHS is
`1 / 2`). -/
theorem not_isCommJordan_strictTruncatedQuasicrystalJordan_neg_four_four :
    ¬ IsCommJordan (StrictTruncatedQuasicrystalJordan ℝ (-4) 4) := by
  intro hj
  let g : Set.Icc (-4 : ℤ) 4 → StrictTruncatedQuasicrystalJordan ℝ (-4) 4 :=
    StrictTruncatedQuasicrystalJordan.gen
  let gm4 := g ⟨-4, by decide⟩; let gm3 := g ⟨-3, by decide⟩
  let gm2 := g ⟨-2, by decide⟩; let gm1 := g ⟨-1, by decide⟩
  let g1 := g ⟨1, by decide⟩
  have hm4 : (fibExplicit 1 0 (-4)).re = -2 := fibExplicit_one_zero_re_values.1
  have hm3 : (fibExplicit 1 0 (-3)).re = -1 := fibExplicit_one_zero_re_values.2.1
  have hm2 : (fibExplicit 1 0 (-2)).re = -1 := fibExplicit_one_zero_re_values.2.2.1
  have hm1 : (fibExplicit 1 0 (-1)).re = 0 := fibExplicit_one_zero_re_values.2.2.2.1
  have h1 : (fibExplicit 1 0 1).re = 1 := fibExplicit_one_zero_re_values.2.2.2.2.2.1
  have hm4_m3 : gm4 * gm3 = 0 := strict_mul_eq_zero hm4 hm3 (Or.inl (by decide))
  have hm4_m2 : gm4 * gm2 = 0 := strict_mul_eq_zero hm4 hm2 (Or.inl (by decide))
  have hm4_m1 : gm4 * gm1 = 0 := strict_mul_eq_zero hm4 hm1 (Or.inl (by decide))
  have hm3_m1 : gm3 * gm1 = 0 := strict_mul_eq_zero hm3 hm1 (Or.inl (by decide))
  have hm3_m2 : gm3 * gm2 = (1 / 2 : ℝ) • (gm4 + gm1) :=
    strict_mul_eq_half hm3 hm2 (by norm_num) (by norm_num)
  have hm2_m1 : gm2 * gm1 = (1 / 2 : ℝ) • (gm4 + g1) :=
    strict_mul_eq_half hm2 hm1 (by norm_num) (by norm_num)
  have hm3_m4 : gm3 * gm4 = 0 := mul_comm gm3 gm4 ▸ hm4_m3
  have hm2_m4 : gm2 * gm4 = 0 := mul_comm gm2 gm4 ▸ hm4_m2
  have hm1_m4 : gm1 * gm4 = 0 := mul_comm gm1 gm4 ▸ hm4_m1
  have hm1_m3 : gm1 * gm3 = 0 := mul_comm gm1 gm3 ▸ hm3_m1
  have hm2_m3 : gm2 * gm3 = (1 / 2 : ℝ) • (gm4 + gm1) := mul_comm gm2 gm3 ▸ hm3_m2
  have hm1_m2 : gm1 * gm2 = (1 / 2 : ℝ) • (gm4 + g1) := mul_comm gm1 gm2 ▸ hm2_m1
  have hm4_m4 : gm4 * gm4 = gm4 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have hm3_m3 : gm3 * gm3 = gm3 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have hm2_m2 : gm2 * gm2 = gm2 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have hm1_m1 : gm1 * gm1 = gm1 := StrictTruncatedQuasicrystalJordan.gen_mul_self _
  have h := congr_arg
    (fun z : StrictTruncatedQuasicrystalJordan ℝ (-4) 4 ↦ z.toFinsupp ⟨-1, by decide⟩)
    (hj.lmul_comm_rmul_rmul (gm3 + gm2) gm3)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hm4_m4, hm3_m3, hm2_m2, hm1_m1,
    hm4_m3, hm3_m4, hm4_m2, hm2_m4, hm4_m1, hm1_m4, hm3_m1, hm1_m3, hm3_m2, hm2_m3, hm2_m1, hm1_m2,
    zero_add, add_zero, smul_zero] at h
  simp only [gm4, gm3, gm1, g1, g, StrictTruncatedQuasicrystalJordan.toFinsupp_add,
    StrictTruncatedQuasicrystalJordan.toFinsupp_smul,
    StrictTruncatedQuasicrystalJordan.toFinsupp_gen,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Subtype.mk.injEq] at h
  norm_num at h

/-- Failure of `IsCommJordan` across all nonempty integer intervals `[lo, hi]` for
`StrictTruncatedQuasicrystalJordan ℝ lo hi`, witnessed at `lo = -1, hi = 2`. -/
theorem not_forall_isCommJordan_strictTruncatedQuasicrystalJordan :
    ¬ ∀ lo hi : ℤ, lo ≤ hi → IsCommJordan (StrictTruncatedQuasicrystalJordan ℝ lo hi) :=
  fun h ↦ not_isCommJordan_strictTruncatedQuasicrystalJordan_neg_one_two (h (-1) 2 (by decide))

/-!
## Standing-Hypothesis Non-Vacuity Witnesses (Sections 5–6)
-/

/-- Standing-hypothesis non-vacuity witness for the Section 5 algebras:
`QuasicrystalJordan ℝ (convex_Ioc 0 1)` and `ExplicitQuasicrystalJordan ℝ α 0` at
`α ∈ {1, 0, 1 / 2}` are all nontrivial. -/
theorem quasicrystalJordan_nonvacuity :
    Nontrivial (QuasicrystalJordan ℝ (convex_Ioc (0 : ℝ) 1)) ∧
      Nontrivial (ExplicitQuasicrystalJordan ℝ 1 0) ∧
      Nontrivial (ExplicitQuasicrystalJordan ℝ 0 0) ∧
      Nontrivial (ExplicitQuasicrystalJordan ℝ (1 / 2) 0) :=
  ⟨QuasicrystalJordan.nontrivial_of_nonempty
      ⟨1, by rw [mem_fibModelSet_iff, map_one, map_one]; exact ⟨zero_lt_one, le_rfl⟩⟩,
    inferInstance, inferInstance, inferInstance⟩

/-- Standing-hypothesis non-vacuity witness for the Section 6 truncated algebra:
`TruncatedQuasicrystalJordan ℝ (-1) 1` is nontrivial and finite-dimensional over `ℝ`. -/
theorem truncatedQuasicrystalJordan_nonvacuity :
    Nontrivial (TruncatedQuasicrystalJordan ℝ (-1) 1) ∧
      Module.Finite ℝ (TruncatedQuasicrystalJordan ℝ (-1) 1) := by
  have : Nonempty (Set.Icc (-1 : ℤ) 1) := ⟨⟨0, by decide⟩⟩
  exact ⟨inferInstance, inferInstance⟩

/-- Standing-hypothesis non-vacuity witness for the Section 6 all-or-nothing strict truncated
algebras: both `StrictTruncatedQuasicrystalJordan ℝ (-1) 2` and
`StrictTruncatedQuasicrystalJordan ℝ (-4) 4` are nontrivial and finite-dimensional over `ℝ`. -/
theorem strictTruncatedQuasicrystalJordan_nonvacuity :
    Nontrivial (StrictTruncatedQuasicrystalJordan ℝ (-1) 2) ∧
      Module.Finite ℝ (StrictTruncatedQuasicrystalJordan ℝ (-1) 2) ∧
      Nontrivial (StrictTruncatedQuasicrystalJordan ℝ (-4) 4) ∧
      Module.Finite ℝ (StrictTruncatedQuasicrystalJordan ℝ (-4) 4) := by
  have : Nonempty (Set.Icc (-1 : ℤ) 2) := ⟨⟨0, by decide⟩⟩
  have : Nonempty (Set.Icc (-4 : ℤ) 4) := ⟨⟨0, by decide⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end

end Papers.arxiv_2302_04044
