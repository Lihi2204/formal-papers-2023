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
# The Fibonacci-Chain Quasicrystal Lie Algebra (Part 1: Bracket, Jacobi, and Table 3)

Formalization of the first half of Section 3 of Daniele Corradetti, David Chester, Raymond
Aschheim, and Klee Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 361–437, Table 3).
-/

namespace Papers.arxiv_2302_04044

public section

open PaperLib PaperLib.GoldenRatioExpansion

/-! ## Carrier and Module API -/

namespace QuasicrystalLie

section ZeroCarrier
variable {R : Type*} {Ω : Set ℝ} [Zero R]
/-- Definitional unfolding of `QuasicrystalLie.ofFinsupp`. -/
theorem ofFinsupp_def (f : fibModelSet Ω →₀ R) : ofFinsupp f = ⟨f⟩ := rfl
/-- Applying `toFinsupp` after `ofFinsupp` recovers the finitely supported vector. -/
@[simp] theorem toFinsupp_ofFinsupp (f : fibModelSet Ω →₀ R) : (ofFinsupp f).toFinsupp = f := rfl
/-- Applying `ofFinsupp` after `toFinsupp` recovers the element of `QuasicrystalLie R Ω`. -/
@[simp] theorem ofFinsupp_toFinsupp (u : QuasicrystalLie R Ω) : ofFinsupp u.toFinsupp = u := rfl
/-- `QuasicrystalLie.ofFinsupp` is injective. -/
theorem ofFinsupp_injective :
    Function.Injective (ofFinsupp : (fibModelSet Ω →₀ R) → QuasicrystalLie R Ω) :=
  fun _ _ h ↦ congrArg toFinsupp h
/-- `QuasicrystalLie.toFinsupp` is injective. -/
theorem toFinsupp_injective :
    Function.Injective (toFinsupp : QuasicrystalLie R Ω → (fibModelSet Ω →₀ R)) :=
  fun _ _ h ↦ QuasicrystalLie.ext h
/-- Injectivity equivalence for `QuasicrystalLie.ofFinsupp`. -/
@[grind =] theorem ofFinsupp_inj {f g : fibModelSet Ω →₀ R} :
    ofFinsupp f = ofFinsupp g ↔ f = g := ofFinsupp_injective.eq_iff
/-- Injectivity simp equivalence for `QuasicrystalLie.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_inj {u v : QuasicrystalLie R Ω} :
    u.toFinsupp = v.toFinsupp ↔ u = v := toFinsupp_injective.eq_iff
/-- When `fibModelSet Ω` is empty, `QuasicrystalLie R Ω` is a subsingleton. -/
theorem subsingleton_of_isEmpty (h : IsEmpty (fibModelSet Ω)) :
    Subsingleton (QuasicrystalLie R Ω) :=
  ⟨fun u v ↦ QuasicrystalLie.ext (Subsingleton.elim u.toFinsupp v.toFinsupp)⟩
end ZeroCarrier

section GenZeroOne
variable {R : Type*} {Ω : Set ℝ} [Zero R] [One R]
/-- Coordinate representation of the basis generator `gen x`. -/
@[simp, grind =] theorem toFinsupp_gen (x : fibModelSet Ω) :
    (gen x : QuasicrystalLie R Ω).toFinsupp = Finsupp.single x 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]
/-- Over a nontrivial ring `R`, the generator map `gen` is injective. -/
theorem gen_injective [NeZero (1 : R)] : Function.Injective (gen (R := R) (Ω := Ω)) := by
  intro x y h
  have hto : Finsupp.single x (1 : R) = Finsupp.single y (1 : R) := by
    simpa [gen_def] using congrArg toFinsupp h
  have hx : (Finsupp.single y (1 : R)) x = 1 := hto ▸ Finsupp.single_eq_same
  by_contra hxy; rw [Finsupp.single_eq_of_ne hxy] at hx; exact one_ne_zero hx.symm
end GenZeroOne

section GroupAndModule
variable {R : Type*} {Ω : Set ℝ} [AddCommGroup R]
/-- Coordinate vector of `0 : QuasicrystalLie R Ω` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero : (0 : QuasicrystalLie R Ω).toFinsupp = 0 := rfl
/-- Wrapping `0 : fibModelSet Ω →₀ R` yields `0 : QuasicrystalLie R Ω`. -/
@[simp, grind =] theorem ofFinsupp_zero : (ofFinsupp 0 : QuasicrystalLie R Ω) = 0 := rfl
/-- Coordinate vector of `u + v` is `u.toFinsupp + v.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_add (u v : QuasicrystalLie R Ω) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp := rfl
/-- `ofFinsupp` preserves addition. -/
@[simp, grind =] theorem ofFinsupp_add (f g : fibModelSet Ω →₀ R) :
    ofFinsupp (f + g) = ofFinsupp f + ofFinsupp g := rfl
/-- Coordinate vector of `-u` is `-u.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_neg (u : QuasicrystalLie R Ω) :
    (-u).toFinsupp = -u.toFinsupp := rfl
/-- `ofFinsupp` preserves negation. -/
@[simp, grind =] theorem ofFinsupp_neg (f : fibModelSet Ω →₀ R) :
    ofFinsupp (-f) = -ofFinsupp f := rfl
/-- Coordinate vector of `u - v` is `u.toFinsupp - v.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_sub (u v : QuasicrystalLie R Ω) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp := rfl
/-- `ofFinsupp` preserves subtraction. -/
@[simp, grind =] theorem ofFinsupp_sub (f g : fibModelSet Ω →₀ R) :
    ofFinsupp (f - g) = ofFinsupp f - ofFinsupp g := rfl
/-- Each generator `gen x` is nonzero over a ring `R` with `1 ≠ 0`. -/
theorem gen_ne_zero [One R] [NeZero (1 : R)] (x : fibModelSet Ω) :
    (gen x : QuasicrystalLie R Ω) ≠ 0 := by
  intro h; have hto :=
    congrArg (fun u : QuasicrystalLie R Ω ↦ u.toFinsupp x) h; simp [gen_def] at hto
/-- Whenever `fibModelSet Ω` is nonempty and `1 ≠ 0` in `R`, `QuasicrystalLie R Ω` is
nontrivial. -/
theorem nontrivial_of_nonempty [One R] [NeZero (1 : R)] (hne : (fibModelSet Ω).Nonempty) :
    Nontrivial (QuasicrystalLie R Ω) :=
  let ⟨x, hx⟩ := hne; ⟨⟨gen ⟨x, hx⟩, 0, gen_ne_zero ⟨x, hx⟩⟩⟩
end GroupAndModule

section RingModule
variable {R : Type*} {Ω : Set ℝ} [Ring R]
/-- Coordinate vector of `r • u` is `r • u.toFinsupp`. -/
@[simp, grind =] theorem toFinsupp_smul (r : R) (u : QuasicrystalLie R Ω) :
    (r • u).toFinsupp = r • u.toFinsupp := rfl
/-- `ofFinsupp` preserves scalar multiplication. -/
@[simp, grind =] theorem ofFinsupp_smul (r : R) (f : fibModelSet Ω →₀ R) :
    ofFinsupp (r • f) = r • ofFinsupp f := rfl
/-- Single-coordinate element `ofFinsupp (Finsupp.single x a)` equals `a • gen x`. -/
@[simp, grind =] theorem ofFinsupp_single (x : fibModelSet Ω) (a : R) :
    ofFinsupp (Finsupp.single x a) = a • gen x := by
  ext y; rw [gen_def, toFinsupp_smul, toFinsupp_ofFinsupp, toFinsupp_ofFinsupp, Finsupp.smul_single,
    smul_eq_mul, mul_one]
/-- Evaluation of `basis R Ω` at `x` is `gen x`. -/
@[simp, grind =] theorem basis_apply (x : fibModelSet Ω) : basis R Ω x = gen x := by
  rw [basis_def, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, ofFinsuppLinearEquiv_apply,
    gen_def]

/-- Induction principle on `QuasicrystalLie R Ω` by single-generator steps. -/
theorem ind_quasicrystal (P : QuasicrystalLie R Ω → Prop) (h0 : P 0)
    (hsingle : ∀ (x : fibModelSet Ω) (a : R) (u : QuasicrystalLie R Ω), P u → P (a • gen x + u))
    (u : QuasicrystalLie R Ω) : P u := by
  rw [← ofFinsupp_toFinsupp u]
  induction u.toFinsupp using Finsupp.induction with
  | zero => exact h0
  | single_add x a f _ _ ih => rw [ofFinsupp_add, ofFinsupp_single]; exact hsingle x a _ ih
end RingModule

end QuasicrystalLie

/-! ## Dirichlet Algebra and Bilinear Lie Bracket -/

section Bracket

/-- The structure map `algebraMap DirichletInt ℝ` evaluates via `dirichletToReal`. -/
theorem algebraMap_dirichlet_real (n : DirichletInt) :
    algebraMap DirichletInt ℝ n = dirichletToReal n := rfl

variable {R : Type*} {Ω : Set ℝ} [CommRing R] [Algebra DirichletInt R]

/-- Evaluation of `quasicrystalLieTable` when `(x + y)* ∈ Ω`. -/
theorem quasicrystalLieTable_of_mem (x y : fibModelSet Ω)
    (h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω) :
    quasicrystalLieTable R Ω x y =
      Finsupp.single ⟨x.1 + y.1, h⟩ (algebraMap DirichletInt R (y.1 - x.1)) := by
  classical rw [quasicrystalLieTable_def]; split_ifs; rfl

/-- Evaluation of `quasicrystalLieTable` when `(x + y)* ∉ Ω`. -/
theorem quasicrystalLieTable_of_notMem (x y : fibModelSet Ω)
    (h : dirichletToReal (dirichletStar (x.1 + y.1)) ∉ Ω) :
    quasicrystalLieTable R Ω x y = 0 := by
  classical rw [quasicrystalLieTable_def]; split_ifs; rfl

/-- Application formula for `quasicrystalLieBracket` in terms of `Finsupp.basisTableMul`. -/
theorem quasicrystalLieBracket_apply (u v : QuasicrystalLie R Ω) :
    quasicrystalLieBracket R Ω u v = QuasicrystalLie.ofFinsupp
      (Finsupp.basisTableMul (quasicrystalLieTable R Ω) u.toFinsupp v.toFinsupp) := by
  simp [quasicrystalLieBracket_def]

/-- Evaluation of `quasicrystalLieBracket` on basis generators `gen x` and `gen y`. -/
theorem quasicrystalLieBracket_gen (x y : fibModelSet Ω) :
    quasicrystalLieBracket R Ω (QuasicrystalLie.gen x) (QuasicrystalLie.gen y) =
      QuasicrystalLie.ofFinsupp (quasicrystalLieTable R Ω x y) := by
  rw [quasicrystalLieBracket_apply, QuasicrystalLie.toFinsupp_gen,
    QuasicrystalLie.toFinsupp_gen, Finsupp.basisTableMul_single_one]

namespace QuasicrystalLie

/-- Defining commutation relation `[L_x, L_y]` on generators:
$[L_x, L_y] = (y - x) L_{x+y}$ if $(x + y)^* \in \Omega$, and $0$ otherwise. -/
theorem bracket_gen (x y : fibModelSet Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω) = by
      classical
      exact if h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω then
        algebraMap DirichletInt R (y.1 - x.1) • gen ⟨x.1 + y.1, h⟩
      else 0 := by
  classical rw [bracket_def, quasicrystalLieBracket_gen]; split_ifs with h
  · rw [quasicrystalLieTable_of_mem x y h, ofFinsupp_single]
  · rw [quasicrystalLieTable_of_notMem x y h, ofFinsupp_zero]

/-- Generator bracket `⁅gen x, gen y⁆` when `(x + y)* ∈ Ω`. -/
theorem bracket_gen_of_mem (x y : fibModelSet Ω)
    (h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω) =
      algebraMap DirichletInt R (y.1 - x.1) • gen ⟨x.1 + y.1, h⟩ := by
  classical rw [bracket_gen]; split_ifs; rfl

/-- Generator bracket `⁅gen x, gen y⁆` when `(x + y)* ∉ Ω`. -/
theorem bracket_gen_of_notMem (x y : fibModelSet Ω)
    (h : dirichletToReal (dirichletStar (x.1 + y.1)) ∉ Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω) = 0 := by
  classical rw [bracket_gen]; split_ifs; rfl

/-- Coordinate expansion of `[L_x, L_y]` displaying the characteristic factor
$\chi_\Omega(x^* + y^*)$ from Eq. `(3.2)` explicitly. -/
theorem toFinsupp_bracket_gen_eq_fibChi (x y z : fibModelSet Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ : QuasicrystalLie R Ω).toFinsupp z =
      if z.1 = x.1 + y.1 then
        (fibChi Ω (dirichletToReal (dirichletStar x.1) +
          dirichletToReal (dirichletStar y.1)) : R) *
          algebraMap DirichletInt R (y.1 - x.1)
      else 0 := by
  have hstar : dirichletToReal (dirichletStar x.1) + dirichletToReal (dirichletStar y.1) =
      dirichletToReal (dirichletStar (x.1 + y.1)) := by rw [map_add, map_add]
  by_cases h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω
  · rw [bracket_gen_of_mem x y h, toFinsupp_smul, toFinsupp_gen, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hstar]
    simp only [GoldenRatioExpansion.fibChi_of_mem h, Int.cast_one, one_mul]
    split_ifs with hz
    · rw [show (⟨x.1 + y.1, h⟩ : fibModelSet Ω) = z from Subtype.ext hz.symm,
        Finsupp.single_eq_same, mul_one]
    · have hzne : (⟨x.1 + y.1, h⟩ : fibModelSet Ω) ≠ z :=
        fun heq ↦ hz (congrArg Subtype.val heq).symm
      simp [hzne]
  · rw [bracket_gen_of_notMem x y h, toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply, hstar]
    simp only [GoldenRatioExpansion.fibChi_of_notMem h, Int.cast_zero, zero_mul, ite_self]

private lemma bracket_zero_left (v : QuasicrystalLie R Ω) :
    ⁅(0 : QuasicrystalLie R Ω), v⁆ = 0 := by simp [bracket_def]
private lemma bracket_zero_right (u : QuasicrystalLie R Ω) :
    ⁅u, (0 : QuasicrystalLie R Ω)⁆ = 0 := by simp [bracket_def]
/-- Left additivity of the quasicrystal bracket. -/
theorem add_bracket (u₁ u₂ v : QuasicrystalLie R Ω) :
    ⁅u₁ + u₂, v⁆ = ⁅u₁, v⁆ + ⁅u₂, v⁆ := by simp [bracket_def]
/-- Right additivity of the quasicrystal bracket. -/
theorem bracket_add (u v₁ v₂ : QuasicrystalLie R Ω) :
    ⁅u, v₁ + v₂⁆ = ⁅u, v₁⁆ + ⁅u, v₂⁆ := by simp [bracket_def]
/-- Left $R$-linearity of the quasicrystal bracket. -/
theorem smul_bracket (r : R) (u v : QuasicrystalLie R Ω) :
    ⁅r • u, v⁆ = r • ⁅u, v⁆ := by simp [bracket_def]
/-- Right $R$-linearity of the quasicrystal bracket. -/
theorem bracket_smul (r : R) (u v : QuasicrystalLie R Ω) :
    ⁅u, r • v⁆ = r • ⁅u, v⁆ := by simp [bracket_def]

private lemma bracket_gen_self (x : fibModelSet Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen x⁆ : QuasicrystalLie R Ω) = 0 := by
  classical rw [bracket_gen]; split_ifs <;> simp

private lemma bracket_gen_skew (x y : fibModelSet Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), gen y⁆ +
      ⁅(gen y : QuasicrystalLie R Ω), gen x⁆ : QuasicrystalLie R Ω) = 0 := by
  by_cases h : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Ω
  · have hyx : dirichletToReal (dirichletStar (y.1 + x.1)) ∈ Ω := by rwa [add_comm]
    rw [bracket_gen_of_mem x y h, bracket_gen_of_mem y x hyx,
      show (⟨y.1 + x.1, hyx⟩ : fibModelSet Ω) = ⟨x.1 + y.1, h⟩ from Subtype.ext (add_comm y.1 x.1),
      ← add_smul, ← map_add, show (y.1 - x.1) + (x.1 - y.1) = 0 by ring, map_zero, zero_smul]
  · rw [bracket_gen_of_notMem x y h, bracket_gen_of_notMem y x (by rwa [add_comm]), add_zero]

private lemma bracket_skew_add_smul (a : R) (u₁ u₂ v : QuasicrystalLie R Ω)
    (h₁ : ⁅u₁, v⁆ + ⁅v, u₁⁆ = 0) (h₂ : ⁅u₂, v⁆ + ⁅v, u₂⁆ = 0) :
    ⁅a • u₁ + u₂, v⁆ + ⁅v, a • u₁ + u₂⁆ = 0 := by
  rw [add_bracket, bracket_add, smul_bracket, bracket_smul,
    show a • ⁅u₁, v⁆ + ⁅u₂, v⁆ + (a • ⁅v, u₁⁆ + ⁅v, u₂⁆) =
      a • (⁅u₁, v⁆ + ⁅v, u₁⁆) + (⁅u₂, v⁆ + ⁅v, u₂⁆) by rw [smul_add]; abel,
    h₁, h₂, smul_zero, add_zero]

private lemma bracket_skew_gen_left (x : fibModelSet Ω) (v : QuasicrystalLie R Ω) :
    ⁅(gen x : QuasicrystalLie R Ω), v⁆ + ⁅v, gen x⁆ = 0 := by
  induction v using ind_quasicrystal with
  | h0 => rw [bracket_zero_right, bracket_zero_left, add_zero]
  | hsingle y b v ih =>
    have h := bracket_skew_add_smul b (gen y) v (gen x) (bracket_gen_skew y x)
      (by rw [add_comm]; exact ih)
    rwa [add_comm]

/-- Antisymmetry of the quasicrystal Lie bracket: `⁅u, v⁆ + ⁅v, u⁆ = 0`. -/
theorem bracket_skew (u v : QuasicrystalLie R Ω) : ⁅u, v⁆ + ⁅v, u⁆ = 0 := by
  induction u using ind_quasicrystal with
  | h0 => rw [bracket_zero_left, bracket_zero_right, add_zero]
  | hsingle x a u ih => exact bracket_skew_add_smul a (gen x) u v (bracket_skew_gen_left x v) ih

/-- Vanishing of the diagonal bracket: `⁅u, u⁆ = 0`. -/
theorem bracket_self (u : QuasicrystalLie R Ω) : ⁅u, u⁆ = 0 := by
  induction u using ind_quasicrystal with
  | h0 => exact bracket_zero_left 0
  | hsingle x a u ih =>
    rw [add_bracket, bracket_add, bracket_add, smul_bracket, bracket_smul, smul_bracket,
      bracket_smul, bracket_gen_self, smul_zero, smul_zero, zero_add, ih, add_zero, ← smul_add,
      bracket_skew, smul_zero]

end QuasicrystalLie

end Bracket

/-! ## Acceptance Windows, Jacobi Identity, and Lie Algebra Structure -/

section JacobiAndLie

/-- Characterization of `IsLieAcceptanceWindow Ω` by two-term sum closure under three-term sums. -/
@[simp, grind =] theorem isLieAcceptanceWindow_iff {Ω : Set ℝ} :
    IsLieAcceptanceWindow Ω ↔ ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ w ∈ Ω, u + v + w ∈ Ω → u + v ∈ Ω :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

private lemma isLieAcceptanceWindow_of_ordConnected_nonneg_or_nonpos {Ω : Set ℝ}
    (hconv : Convex ℝ Ω) (hsign : (∀ x ∈ Ω, 0 ≤ x) ∨ (∀ x ∈ Ω, x ≤ 0)) :
    IsLieAcceptanceWindow Ω where
  add_mem_left_of_add_three_mem u hu v hv w hw huvw := by
    rcases hsign with hpos | hneg
    · exact hconv.ordConnected.out hu huvw ⟨by linarith [hpos v hv], by linarith [hpos w hw]⟩
    · exact hconv.ordConnected.out huvw hu ⟨by linarith [hneg w hw], by linarith [hneg v hv]⟩

/-- Every closed interval `Set.Icc a b` with `0 ≤ a * b` satisfies `IsLieAcceptanceWindow`. -/
theorem isLieAcceptanceWindow_Icc_of_nonneg_mul {a b : ℝ} (hab : 0 ≤ a * b) :
    IsLieAcceptanceWindow (Set.Icc a b) := by
  refine isLieAcceptanceWindow_of_ordConnected_nonneg_or_nonpos (convex_Icc a b) ?_
  rcases mul_nonneg_iff.mp hab with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact Or.inl fun _ hx ↦ ha.trans hx.1
  · exact Or.inr fun _ hx ↦ hx.2.trans hb

/-- Every half-open interval `Set.Ioc a b` with `0 ≤ a * b` satisfies `IsLieAcceptanceWindow`. -/
theorem isLieAcceptanceWindow_Ioc_of_nonneg_mul {a b : ℝ} (hab : 0 ≤ a * b) :
    IsLieAcceptanceWindow (Set.Ioc a b) := by
  refine isLieAcceptanceWindow_of_ordConnected_nonneg_or_nonpos (convex_Ioc a b) ?_
  rcases mul_nonneg_iff.mp hab with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact Or.inl fun _ hx ↦ ha.trans hx.1.le
  · exact Or.inr fun _ hx ↦ hx.2.trans hb

/-- The canonical defect acceptance window `[0, 1]` satisfies `IsLieAcceptanceWindow`. -/
instance instIsLieAcceptanceWindowIccZeroOne : IsLieAcceptanceWindow (Set.Icc (0 : ℝ) 1) :=
  isLieAcceptanceWindow_Icc_of_nonneg_mul (by norm_num)

/-- The standard acceptance window `(0, 1]` satisfies `IsLieAcceptanceWindow`. -/
instance instIsLieAcceptanceWindowIocZeroOne : IsLieAcceptanceWindow (Set.Ioc (0 : ℝ) 1) :=
  isLieAcceptanceWindow_Ioc_of_nonneg_mul (by norm_num)

variable {R : Type*} {Ω : Set ℝ} [CommRing R] [Algebra DirichletInt R]

namespace QuasicrystalLie

private lemma bracket_gen_bracket_gen_of_notMem (x y z : fibModelSet Ω)
    (h : dirichletToReal (dirichletStar (x.1 + y.1 + z.1)) ∉ Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), gen z⁆⁆ :
      QuasicrystalLie R Ω) = 0 := by
  by_cases hyz : dirichletToReal (dirichletStar (y.1 + z.1)) ∈ Ω
  · rw [bracket_gen_of_mem y z hyz, bracket_smul,
      bracket_gen_of_notMem x ⟨y.1 + z.1, hyz⟩ (by simpa [add_assoc] using h), smul_zero]
  · rw [bracket_gen_of_notMem y z hyz, bracket_zero_right]

private lemma bracket_gen_bracket_gen_of_mem (x y z : fibModelSet Ω)
    (hyz : dirichletToReal (dirichletStar (y.1 + z.1)) ∈ Ω)
    (hxyz : dirichletToReal (dirichletStar (x.1 + y.1 + z.1)) ∈ Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), gen z⁆⁆ :
      QuasicrystalLie R Ω) =
      algebraMap DirichletInt R ((z.1 - y.1) * (y.1 + z.1 - x.1)) •
        gen ⟨x.1 + y.1 + z.1, hxyz⟩ := by
  have hxyz' : dirichletToReal (dirichletStar (x.1 + (y.1 + z.1))) ∈ Ω := by
    simpa [add_assoc] using hxyz
  rw [bracket_gen_of_mem y z hyz, bracket_smul,
    bracket_gen_of_mem x ⟨y.1 + z.1, hyz⟩ hxyz', smul_smul,
    show (⟨x.1 + (y.1 + z.1), hxyz'⟩ : fibModelSet Ω) = ⟨x.1 + y.1 + z.1, hxyz⟩ from
      Subtype.ext (add_assoc x.1 y.1 z.1).symm, ← map_mul, mul_comm]

private lemma jacobi_gen [IsLieAcceptanceWindow Ω] (x y z : fibModelSet Ω) :
    (⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), gen z⁆⁆ +
        ⁅(gen y : QuasicrystalLie R Ω), ⁅(gen z : QuasicrystalLie R Ω), gen x⁆⁆ +
        ⁅(gen z : QuasicrystalLie R Ω), ⁅(gen x : QuasicrystalLie R Ω), gen y⁆⁆ :
      QuasicrystalLie R Ω) = 0 := by
  have hyzx_eq : y.1 + z.1 + x.1 = x.1 + y.1 + z.1 := by ring
  have hzxy_eq : z.1 + x.1 + y.1 = x.1 + y.1 + z.1 := by ring
  by_cases hxyz : dirichletToReal (dirichletStar (x.1 + y.1 + z.1)) ∈ Ω
  · have hyzx : dirichletToReal (dirichletStar (y.1 + z.1 + x.1)) ∈ Ω := hyzx_eq ▸ hxyz
    have hzxy : dirichletToReal (dirichletStar (z.1 + x.1 + y.1)) ∈ Ω := hzxy_eq ▸ hxyz
    have hadd : ∀ a b c : fibModelSet Ω, dirichletToReal (dirichletStar (a.1 + b.1 + c.1)) ∈ Ω →
        dirichletToReal (dirichletStar (a.1 + b.1)) ∈ Ω := fun a b c habc ↦ by
      simpa [map_add] using IsLieAcceptanceWindow.add_mem_left_of_add_three_mem
        _ (mem_fibModelSet_iff.mp a.2) _ (mem_fibModelSet_iff.mp b.2)
        _ (mem_fibModelSet_iff.mp c.2) (by simpa [map_add] using habc)
    rw [bracket_gen_bracket_gen_of_mem x y z (hadd y z x hyzx) hxyz,
      bracket_gen_bracket_gen_of_mem y z x (hadd z x y hzxy) hyzx,
      bracket_gen_bracket_gen_of_mem z x y (hadd x y z hxyz) hzxy,
      show (⟨y.1 + z.1 + x.1, hyzx⟩ : fibModelSet Ω) = ⟨x.1 + y.1 + z.1, hxyz⟩ from
        Subtype.ext hyzx_eq,
      show (⟨z.1 + x.1 + y.1, hzxy⟩ : fibModelSet Ω) = ⟨x.1 + y.1 + z.1, hxyz⟩ from
        Subtype.ext hzxy_eq,
      ← add_smul, ← add_smul, ← map_add, ← map_add,
      show (z.1 - y.1) * (y.1 + z.1 - x.1) + (x.1 - z.1) * (z.1 + x.1 - y.1) +
        (y.1 - x.1) * (x.1 + y.1 - z.1) = 0 by ring, map_zero, zero_smul]
  · rw [bracket_gen_bracket_gen_of_notMem x y z hxyz,
      bracket_gen_bracket_gen_of_notMem y z x (hyzx_eq ▸ hxyz),
      bracket_gen_bracket_gen_of_notMem z x y (hzxy_eq ▸ hxyz), add_zero, add_zero]

private lemma jacobi_add_smul_first (x : fibModelSet Ω) (a : R) (u v w : QuasicrystalLie R Ω) :
    (⁅a • (gen x : QuasicrystalLie R Ω) + u, ⁅v, w⁆⁆ +
      ⁅v, ⁅w, a • gen x + u⁆⁆ + ⁅w, ⁅a • gen x + u, v⁆⁆) =
      a • (⁅(gen x : QuasicrystalLie R Ω), ⁅v, w⁆⁆ + ⁅v, ⁅w, gen x⁆⁆ +
        ⁅w, ⁅(gen x : QuasicrystalLie R Ω), v⁆⁆) + (⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆) := by
  simp only [add_bracket, bracket_add, smul_bracket, bracket_smul, smul_add]; abel

private lemma jacobi_cycle (u v w : QuasicrystalLie R Ω) :
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ + ⁅u, ⁅v, w⁆⁆ := by abel

private lemma jacobi_right_gen [IsLieAcceptanceWindow Ω]
    (x y : fibModelSet Ω) (w : QuasicrystalLie R Ω) :
    ⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), w⁆⁆ +
      ⁅(gen y : QuasicrystalLie R Ω), ⁅w, gen x⁆⁆ +
      ⁅w, ⁅(gen x : QuasicrystalLie R Ω), gen y⁆⁆ = 0 := by
  induction w using ind_quasicrystal with
  | h0 => simp [bracket_zero_left, bracket_zero_right]
  | hsingle z c w ih =>
    rw [jacobi_cycle (gen x : QuasicrystalLie R Ω) (gen y),
      jacobi_cycle (gen y : QuasicrystalLie R Ω), jacobi_add_smul_first]
    have hz : ⁅(gen z : QuasicrystalLie R Ω), ⁅(gen x : QuasicrystalLie R Ω),
          (gen y : QuasicrystalLie R Ω)⁆⁆ +
        ⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), gen z⁆⁆ +
        ⁅(gen y : QuasicrystalLie R Ω), ⁅(gen z : QuasicrystalLie R Ω), gen x⁆⁆ = 0 := by
      rw [← jacobi_cycle (gen y : QuasicrystalLie R Ω) (gen z),
        ← jacobi_cycle (gen x : QuasicrystalLie R Ω) (gen y)]; exact jacobi_gen x y z
    rw [hz, smul_zero, zero_add, ← jacobi_cycle (gen y : QuasicrystalLie R Ω) w,
      ← jacobi_cycle (gen x : QuasicrystalLie R Ω) (gen y)]; exact ih

private lemma jacobi_left_gen [IsLieAcceptanceWindow Ω]
    (x : fibModelSet Ω) (v w : QuasicrystalLie R Ω) :
    ⁅(gen x : QuasicrystalLie R Ω), ⁅v, w⁆⁆ + ⁅v, ⁅w, gen x⁆⁆ +
      ⁅w, ⁅(gen x : QuasicrystalLie R Ω), v⁆⁆ = 0 := by
  induction v using ind_quasicrystal with
  | h0 => simp [bracket_zero_left, bracket_zero_right]
  | hsingle y b v ih =>
    rw [jacobi_cycle (gen x) (b • gen y + v) w, jacobi_add_smul_first]
    have hy : ⁅(gen y : QuasicrystalLie R Ω), ⁅w, gen x⁆⁆ +
        ⁅w, ⁅(gen x : QuasicrystalLie R Ω), gen y⁆⁆ +
        ⁅(gen x : QuasicrystalLie R Ω), ⁅(gen y : QuasicrystalLie R Ω), w⁆⁆ = 0 := by
      rw [← jacobi_cycle]; exact jacobi_right_gen x y w
    rw [hy, smul_zero, zero_add, ← jacobi_cycle]; exact ih

end QuasicrystalLie

/-- Jacobi identity on `QuasicrystalLie R Ω` whenever `Ω` satisfies `IsLieAcceptanceWindow`. -/
theorem quasicrystalLie_jacobi [IsLieAcceptanceWindow Ω] (u v w : QuasicrystalLie R Ω) :
    ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
  induction u using QuasicrystalLie.ind_quasicrystal with
  | h0 => simp [QuasicrystalLie.bracket_zero_left, QuasicrystalLie.bracket_zero_right]
  | hsingle x a u ih =>
    rw [QuasicrystalLie.jacobi_add_smul_first, QuasicrystalLie.jacobi_left_gen, ih,
      smul_zero, add_zero]

namespace QuasicrystalLie

/-- `LieRing` instance on `QuasicrystalLie R Ω` when `Ω` satisfies `IsLieAcceptanceWindow`. -/
noncomputable instance instLieRing [IsLieAcceptanceWindow Ω] : LieRing (QuasicrystalLie R Ω) where
  add_lie := add_bracket; lie_add := bracket_add; lie_self := bracket_self
  leibniz_lie u v w := by
    have hj := quasicrystalLie_jacobi u v w
    have h1 : ⁅w, u⁆ = -⁅u, w⁆ := eq_neg_of_add_eq_zero_left (bracket_skew w u)
    have h2 : ⁅w, ⁅u, v⁆⁆ = -⁅⁅u, v⁆, w⁆ := eq_neg_of_add_eq_zero_left (bracket_skew w ⁅u, v⁆)
    have hneg : ⁅v, -⁅u, w⁆⁆ = -⁅v, ⁅u, w⁆⁆ := (quasicrystalLieBracket R Ω v).map_neg ⁅u, w⁆
    rw [h1, h2, hneg] at hj; exact sub_eq_zero.mp (by rw [← hj]; abel)

/-- `LieAlgebra R` instance on `QuasicrystalLie R Ω` when `Ω` satisfies
`IsLieAcceptanceWindow`. -/
noncomputable instance instLieAlgebra [IsLieAcceptanceWindow Ω] :
    LieAlgebra R (QuasicrystalLie R Ω) where
  lie_smul := bracket_smul

end QuasicrystalLie

/-- Explicit `LieRing` structure on `QuasicrystalLie R (Set.Icc a b)` for `0 ≤ a * b`. -/
@[expose, instance_reducible] noncomputable def quasicrystalLieRingOfIcc {a b : ℝ} (hab : 0 ≤
  a * b) :
    LieRing (QuasicrystalLie R (Set.Icc a b)) :=
  @QuasicrystalLie.instLieRing R (Set.Icc a b) _ _ (isLieAcceptanceWindow_Icc_of_nonneg_mul hab)
/-- Explicit `LieAlgebra R` structure on `QuasicrystalLie R (Set.Icc a b)` for `0 ≤ a * b`. -/
@[expose, instance_reducible] noncomputable def quasicrystalLieAlgebraOfIcc {a b : ℝ} (hab : 0 ≤
  a * b) :
    let _instRing := quasicrystalLieRingOfIcc (R := R) hab
    LieAlgebra R (QuasicrystalLie R (Set.Icc a b)) :=
  @QuasicrystalLie.instLieAlgebra R (Set.Icc a b) _ _ (isLieAcceptanceWindow_Icc_of_nonneg_mul hab)
/-- Explicit `LieRing` structure on `QuasicrystalLie R (Set.Ioc a b)` for `0 ≤ a * b`. -/
@[expose, instance_reducible] noncomputable def quasicrystalLieRingOfIoc {a b : ℝ} (hab : 0 ≤
  a * b) :
    LieRing (QuasicrystalLie R (Set.Ioc a b)) :=
  @QuasicrystalLie.instLieRing R (Set.Ioc a b) _ _ (isLieAcceptanceWindow_Ioc_of_nonneg_mul hab)
/-- Explicit `LieAlgebra R` structure on `QuasicrystalLie R (Set.Ioc a b)` for `0 ≤ a * b`. -/
@[expose, instance_reducible] noncomputable def quasicrystalLieAlgebraOfIoc {a b : ℝ} (hab : 0 ≤
  a * b) :
    let _instRing := quasicrystalLieRingOfIoc (R := R) hab
    LieAlgebra R (QuasicrystalLie R (Set.Ioc a b)) :=
  @QuasicrystalLie.instLieAlgebra R (Set.Ioc a b) _ _ (isLieAcceptanceWindow_Ioc_of_nonneg_mul hab)

end JacobiAndLie

/-! ## Defect Chain Eq. `(3.1)`, Table 3, and Line 423 Sign Erratum -/

namespace QuasicrystalLie

section Table3

private lemma dirichletStar_rat_bounds (b : ℤ) :
    (b : ℝ) * (if 0 ≤ b then 161 / 100 else 162 / 100) ≤ (b : ℝ) * Real.goldenRatio ∧
      (b : ℝ) * Real.goldenRatio ≤ (b : ℝ) * (if 0 ≤ b then 162 / 100 else 161 / 100) := by
  have h1 : (161 / 100 : ℝ) < Real.goldenRatio := by
    have hs : (222 / 100 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.goldenRatio]; linarith
  have h2 : Real.goldenRatio < (162 / 100 : ℝ) := by
    have hs : Real.sqrt 5 < (224 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]; linarith
  by_cases hb : 0 ≤ b
  · have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
    simp only [hb, ↓reduceIte]
    exact ⟨mul_le_mul_of_nonneg_left h1.le hbR, mul_le_mul_of_nonneg_left h2.le hbR⟩
  · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hb
    simp only [hb, ↓reduceIte]
    exact ⟨mul_le_mul_of_nonpos_left h2.le hbR, mul_le_mul_of_nonpos_left h1.le hbR⟩

/-- Rational-bound criterion for membership of `⟨a, b⟩ : DirichletInt` in
`fibModelSet (Set.Icc 0 1)`. -/
theorem mem_fibModelSet_Icc_zero_one_of_bounds (a b : ℤ)
    (hlo : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) - (b : ℝ) * (if 0 ≤ b then 162 / 100 else 161 / 100))
    (hhi : (a : ℝ) + (b : ℝ) - (b : ℝ) * (if 0 ≤ b then 161 / 100 else 162 / 100) ≤ 1) :
    (⟨a, b⟩ : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
  rw [mem_fibModelSet_iff, dirichletToReal_dirichletStar_eq, Set.mem_Icc]
  obtain ⟨hb1, hb2⟩ := dirichletStar_rat_bounds b; exact ⟨by linarith, by linarith⟩

private lemma notMem_fibModelSet_Icc_zero_one_of_bounds (a b : ℤ)
    (hgt : (1 : ℝ) < (a : ℝ) + (b : ℝ) - (b : ℝ) * (if 0 ≤ b then 162 / 100 else 161 / 100)) :
    (⟨a, b⟩ : DirichletInt) ∉ fibModelSet (Set.Icc (0 : ℝ) 1) := by
  rw [mem_fibModelSet_iff, dirichletToReal_dirichletStar_eq, Set.mem_Icc, not_and_or]
  right; push Not; obtain ⟨_, hb2⟩ := dirichletStar_rat_bounds b; linarith

/-- Membership of `0 : DirichletInt` in `fibModelSet (Set.Icc 0 1)`. -/
theorem zero_mem_fibModelSet_Icc_zero_one :
    (0 : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
  rw [mem_fibModelSet_iff, map_zero, map_zero]; exact ⟨le_rfl, zero_le_one⟩

/-- Membership of `1 : DirichletInt` in `fibModelSet (Set.Icc 0 1)`. -/
theorem one_mem_fibModelSet_Icc_zero_one :
    (1 : DirichletInt) ∈ fibModelSet (Set.Icc (0 : ℝ) 1) := by
  rw [mem_fibModelSet_iff, map_one, map_one]; exact ⟨zero_le_one, le_rfl⟩

variable {R : Type*} [CommRing R] [Algebra DirichletInt R]

/-- Fundamental commutation relation `[L_0, L_1] = L_1` in `QuasicrystalLie R (Set.Icc 0 1)`. -/
theorem bracket_gen_zero_one :
    (⁅(gen ⟨0, zero_mem_fibModelSet_Icc_zero_one⟩ : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)),
        gen ⟨1, one_mem_fibModelSet_Icc_zero_one⟩⁆ :
      QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) =
      gen ⟨1, one_mem_fibModelSet_Icc_zero_one⟩ := by
  have h01 : dirichletToReal (dirichletStar ((0 : DirichletInt) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [zero_add]; exact mem_fibModelSet_iff.mp one_mem_fibModelSet_Icc_zero_one
  rw [bracket_gen_of_mem _ _ h01,
    show (⟨(0 : DirichletInt) + 1, h01⟩ : fibModelSet (Set.Icc (0 : ℝ) 1)) =
      ⟨1, one_mem_fibModelSet_Icc_zero_one⟩ from Subtype.ext (zero_add 1),
    sub_zero, map_one, one_smul]

/-- For every $y \in \mathcal{F}([0, 1])$ with $y \neq 0$, `[L_1, L_y] = 0`. -/
theorem bracket_gen_one_eq_zero_of_ne_zero {y : fibModelSet (Set.Icc (0 : ℝ) 1)} (hy : y.1 ≠ 0) :
    (⁅(gen ⟨1, one_mem_fibModelSet_Icc_zero_one⟩ : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)),
        gen y⁆ :
      QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) = 0 := by
  refine bracket_gen_of_notMem _ _ ?_; rw [Set.mem_Icc, not_and_or]; right; push Not
  have hy_mem := mem_fibModelSet_iff.mp y.2
  have hy_ne : dirichletToReal (dirichletStar y.1) ≠ 0 := fun h ↦
    hy (dirichletToReal_star_injective (by simpa [map_zero] using h))
  have hy_pos : 0 < dirichletToReal (dirichletStar y.1) := lt_of_le_of_ne hy_mem.1 hy_ne.symm
  rw [map_add, map_add, map_one, map_one]; linarith

end Table3

end QuasicrystalLie

/-- Defect-chain coordinate decomposition Eq. `(3.1)`:
$\mathcal{F}([0, 1]) = \{0\} \cup \mathrm{range}(\mathcal{F}_{1,0})$. -/
theorem fibModelSet_Icc_zero_one_eq_insert_range :
    fibModelSet (Set.Icc (0 : ℝ) 1) = insert 0 (Set.range (fibExplicit 1 0)) := by
  have hrange : fibModelSet (Set.Ioc (0 : ℝ) 1) = Set.range (fibExplicit 1 0) := by
    simpa using fibModelSet_Ioc_eq_range_fibExplicit 1 0
  ext n; rw [Set.mem_insert_iff, ← hrange, mem_fibModelSet_iff, mem_fibModelSet_iff, Set.mem_Icc,
    Set.mem_Ioc]
  refine ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).elim
    (fun hz ↦ Or.inl (dirichletToReal_star_injective (by simpa [map_zero] using hz.symm)))
    (fun hp ↦ Or.inr ⟨hp, h1⟩), ?_⟩
  rintro (rfl | ⟨hp, h1⟩)
  · exact ⟨by simp, by simp⟩
  · exact ⟨hp.le, h1⟩

/-- `QuasicrystalLie ℝ (Set.Icc 0 1)` is non-abelian (`[L_0, L_1] = L_1 ≠ 0`). -/
theorem not_isLieAbelian_quasicrystalLie_Icc_zero_one :
    ¬ IsLieAbelian (QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) := by
  intro h
  have h0 : (⁅(QuasicrystalLie.gen ⟨0, QuasicrystalLie.zero_mem_fibModelSet_Icc_zero_one⟩ :
        QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)),
      QuasicrystalLie.gen ⟨1, QuasicrystalLie.one_mem_fibModelSet_Icc_zero_one⟩⁆ :
      QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) = 0 := trivial_lie_zero _ _ _ _
  rw [QuasicrystalLie.bracket_gen_zero_one] at h0; exact QuasicrystalLie.gen_ne_zero _ h0

section Table3Matrix

open QuasicrystalLie

private lemma t3_eq {R : Type*} [CommRing R] [Algebra DirichletInt R]
    {x y z : fibModelSet (Set.Icc (0 : ℝ) 1)} {a b : ℤ}
    (hxy : x.1 + y.1 = z.1) (hsub : y.1 - x.1 = ⟨a, b⟩) :
    (⁅(gen x : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)), gen y⁆ :
      QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) = algebraMap DirichletInt R ⟨a, b⟩ • gen z := by
  have hz : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hxy]; exact mem_fibModelSet_iff.mp z.2
  rw [bracket_gen_of_mem x y hz,
    show (⟨x.1 + y.1, hz⟩ : fibModelSet (Set.Icc (0 : ℝ) 1)) = z from Subtype.ext hxy, hsub]

private lemma t3_zero {R : Type*} [CommRing R] [Algebra DirichletInt R]
    {x y : fibModelSet (Set.Icc (0 : ℝ) 1)} {w : DirichletInt}
    (hw : w ∉ fibModelSet (Set.Icc (0 : ℝ) 1)) (hxy : x.1 + y.1 = w) :
    (⁅(gen x : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)), gen y⁆ :
      QuasicrystalLie R (Set.Icc (0 : ℝ) 1)) = 0 := by
  refine bracket_gen_of_notMem x y ?_; rw [hxy]; exact mem_fibModelSet_iff.not.mp hw

private lemma t3_row5 {α β : Type*} {y₀ y₁ y₂ y₃ y₄ : α} {f : α → β} {z₀ z₁ z₂ z₃ z₄ : β}
    (h₀ : f y₀ = z₀) (h₁ : f y₁ = z₁) (h₂ : f y₂ = z₂) (h₃ : f y₃ = z₃) (h₄ : f y₄ = z₄) :
    [y₀, y₁, y₂, y₃, y₄].map f = [z₀, z₁, z₂, z₃, z₄] := by simp [h₀, h₁, h₂, h₃, h₄]

private lemma t3_row9 {α β : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : α} {f : α → β}
    {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ : β}
    (h₀ : f x₀ = r₀) (h₁ : f x₁ = r₁) (h₂ : f x₂ = r₂) (h₃ : f x₃ = r₃) (h₄ : f x₄ = r₄)
    (h₅ : f x₅ = r₅) (h₆ : f x₆ = r₆) (h₇ : f x₇ = r₇) (h₈ : f x₈ = r₈) :
    [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈].map f = [r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈] := by
  simp [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

/-- Verification of all 45 commutation relations on sample generators of
`QuasicrystalLie R (Set.Icc 0 1)` over any commutative `DirichletInt`-algebra `R` (Table 3). -/
theorem quasicrystalLie_table3 (R : Type*) [CommRing R] [Algebra DirichletInt R] :
    let x_2_4 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨-2, -4⟩, mem_fibModelSet_Icc_zero_one_of_bounds (-2) (-4) (by norm_num) (by norm_num)⟩
    let x_1_3 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨-1, -3⟩, mem_fibModelSet_Icc_zero_one_of_bounds (-1) (-3) (by norm_num) (by norm_num)⟩
    let x_1_2 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨-1, -2⟩, mem_fibModelSet_Icc_zero_one_of_bounds (-1) (-2) (by norm_num) (by norm_num)⟩
    let x_0_1 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨0, -1⟩, mem_fibModelSet_Icc_zero_one_of_bounds 0 (-1) (by norm_num) (by norm_num)⟩
    let x00 : fibModelSet (Set.Icc (0 : ℝ) 1) := ⟨0, zero_mem_fibModelSet_Icc_zero_one⟩
    let x10 : fibModelSet (Set.Icc (0 : ℝ) 1) := ⟨1, one_mem_fibModelSet_Icc_zero_one⟩
    let x11 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨1, 1⟩, mem_fibModelSet_Icc_zero_one_of_bounds 1 1 (by norm_num) (by norm_num)⟩
    let x22 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨2, 2⟩, mem_fibModelSet_Icc_zero_one_of_bounds 2 2 (by norm_num) (by norm_num)⟩
    let x23 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨2, 3⟩, mem_fibModelSet_Icc_zero_one_of_bounds 2 3 (by norm_num) (by norm_num)⟩
    let x34 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨3, 4⟩, mem_fibModelSet_Icc_zero_one_of_bounds 3 4 (by norm_num) (by norm_num)⟩
    let x45 : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨4, 5⟩, mem_fibModelSet_Icc_zero_one_of_bounds 4 5 (by norm_num) (by norm_num)⟩
    let rows := [x_2_4, x_1_3, x_1_2, x_0_1, x00, x10, x11, x22, x23]
    let cols := [x00, x10, x11, x22, x23]
    let s (a b : ℤ) (z : fibModelSet (Set.Icc (0 : ℝ) 1)) :
        QuasicrystalLie R (Set.Icc (0 : ℝ) 1) := algebraMap DirichletInt R ⟨a, b⟩ • gen z
    rows.map (fun x ↦ cols.map (fun y ↦
      (⁅(gen x : QuasicrystalLie R (Set.Icc (0 : ℝ) 1)), gen y⁆ :
        QuasicrystalLie R (Set.Icc (0 : ℝ) 1)))) =
      [ [s 2 4 x_2_4,    0, s 3 5 x_1_3,  0,          s 4 7 x_0_1],
        [s 1 3 x_1_3,    0, 0,            0,          s 3 6 x10],
        [s 1 2 x_1_2,    0, s 2 3 x_0_1,  s 3 4 x10,  s 3 5 x11],
        [s 0 1 x_0_1,    0, s 1 2 x10,    0,          s 2 4 x22],
        [0,              gen x10, s 1 1 x11, s 2 2 x22, s 2 3 x23],
        [s (-1) 0 x10,   0, 0,            0,          0],
        [s (-1) (-1) x11, 0, 0,           0,          s 1 2 x34],
        [s (-2) (-2) x22, 0, 0,           0,          s 0 1 x45],
        [s (-2) (-3) x23, 0, s (-1) (-2) x34, s 0 (-1) x45, 0] ] := by
  intro x_2_4 x_1_3 x_1_2 x_0_1 x00 x10 x11 x22 x23 x34 x45 rows cols s
  have hn14 := notMem_fibModelSet_Icc_zero_one_of_bounds (-1) (-4) (by norm_num)
  have hn03 := notMem_fibModelSet_Icc_zero_one_of_bounds 0 (-3) (by norm_num)
  have hn02 := notMem_fibModelSet_Icc_zero_one_of_bounds 0 (-2) (by norm_num)
  have hn1_1 := notMem_fibModelSet_Icc_zero_one_of_bounds 1 (-1) (by norm_num)
  have hn21 := notMem_fibModelSet_Icc_zero_one_of_bounds 2 1 (by norm_num)
  have hn32 := notMem_fibModelSet_Icc_zero_one_of_bounds 3 2 (by norm_num)
  have hn33 := notMem_fibModelSet_Icc_zero_one_of_bounds 3 3 (by norm_num)
  have e := @t3_eq R _ _; have z := @t3_zero R _ _
  refine t3_row9
    (t3_row5 (e rfl (by decide)) (z hn14 rfl) (e rfl (by decide)) (z hn02 rfl) (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (z hn03 rfl) (z hn02 rfl) (z hn1_1 rfl) (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (z hn02 rfl) (e rfl (by decide)) (e rfl (by decide))
      (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (z hn1_1 rfl) (e rfl (by decide)) (z hn21 rfl) (e rfl (by decide)))
    (t3_row5 (bracket_self _) bracket_gen_zero_one (e rfl (by decide)) (e rfl (by decide))
      (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (bracket_self _) (z hn21 rfl) (z hn32 rfl) (z hn33 rfl))
    (t3_row5 (e rfl (by decide)) (z hn21 rfl) (bracket_self _) (z hn33 rfl) (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (z hn32 rfl) (z hn33 rfl) (bracket_self _) (e rfl (by decide)))
    (t3_row5 (e rfl (by decide)) (z hn33 rfl) (e rfl (by decide)) (e rfl (by decide))
      (bracket_self _))

end Table3Matrix

/-- Line 423 Jacobi nested-bracket sign erratum: for `x = 0, y = 1 + τ, z = 2 + 3τ ∈
fibModelSet (Set.Icc 0 1)` (`w = x + y + z = 3 + 4τ`), `[L_z, [L_x, L_y]]` differs from
`(y - x) * (x + y + z) • L_{x + y + z}` over `ℝ`. -/
theorem bracket_gen_jacobi_term_ne_add :
    let x : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨0, QuasicrystalLie.zero_mem_fibModelSet_Icc_zero_one⟩
    let y : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨1, 1⟩,
        QuasicrystalLie.mem_fibModelSet_Icc_zero_one_of_bounds 1 1 (by norm_num) (by norm_num)⟩
    let z : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨2, 3⟩,
        QuasicrystalLie.mem_fibModelSet_Icc_zero_one_of_bounds 2 3 (by norm_num) (by norm_num)⟩
    let w : fibModelSet (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨3, 4⟩,
        QuasicrystalLie.mem_fibModelSet_Icc_zero_one_of_bounds 3 4 (by norm_num) (by norm_num)⟩
    x.1 + y.1 + z.1 = w.1 ∧
      (⁅(QuasicrystalLie.gen z : QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)),
          (⁅(QuasicrystalLie.gen x : QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)),
            QuasicrystalLie.gen y⁆ : QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1))⁆ :
        QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1)) ≠
        algebraMap DirichletInt ℝ ((y.1 - x.1) * (x.1 + y.1 + z.1)) • QuasicrystalLie.gen w := by
  intro x y z w
  refine ⟨rfl, fun heq ↦ ?_⟩
  have hxy : dirichletToReal (dirichletStar (x.1 + y.1)) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show x.1 + y.1 = y.1 from rfl]; exact mem_fibModelSet_iff.mp y.2
  have hzxy : dirichletToReal (dirichletStar (z.1 + (x.1 + y.1))) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show z.1 + (x.1 + y.1) = w.1 from rfl]; exact mem_fibModelSet_iff.mp w.2
  rw [QuasicrystalLie.bracket_gen_of_mem (R := ℝ) x y hxy, QuasicrystalLie.bracket_smul,
    QuasicrystalLie.bracket_gen_of_mem (R := ℝ) z _ hzxy, smul_smul,
    show (⟨z.1 + (x.1 + y.1), hzxy⟩ : fibModelSet (Set.Icc (0 : ℝ) 1)) =
      w from Subtype.ext rfl] at heq
  have hcoeff := congrArg (fun u : QuasicrystalLie ℝ (Set.Icc (0 : ℝ) 1) ↦ u.toFinsupp w) heq
  simp only [QuasicrystalLie.toFinsupp_smul, QuasicrystalLie.toFinsupp_gen,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    algebraMap_dirichlet_real, map_mul, map_sub, map_add, dirichletToReal_apply] at hcoeff
  norm_num at hcoeff
  rcases hcoeff with h1 | h2 <;> linarith [Real.goldenRatio_pos]

end

end Papers.arxiv_2302_04044
