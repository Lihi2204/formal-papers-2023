module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Free
public import Papers.arxiv_2307_07823.FreePoissonField
public import Papers.arxiv_2307_07823.WeightedVeronese

import PaperLib.Algebra.Lie.FreeLieAlgebra
import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Derivations and Locally Nilpotent Derivations of Veronese Subalgebras of Free Poisson Algebras

This module formalizes the `d`-grading from Section 2 and the derivation and locally
nilpotent derivation extension theorems from Section 3 of
Aitzhanova, Makar-Limanov, and Umirbaev (`arXiv:2307.07823v1`):

1. **Mod-`d` grading and `d`-graded Poisson derivations** (`namespace FreePoissonAlgebra`):
   coarsening `FreePoissonAlgebra.homogeneousSubmodule R σ` modulo `d : ℕ` yields the internal
   `ZMod d`-grading `FreePoissonAlgebra.modSubmodule R σ d` over any commutative ring `R`,
   identifying `GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d` with the degree-`0`
   piece (`mem_veroneseSubalgebra_iff_mem_modSubmodule_zero`) and satisfying
   `{P_i, P_j} ⊆ P_{i + j}` (`bracket_mem_modSubmodule`). Any `d`-graded Poisson derivation
   (`FreePoissonAlgebra.IsModGraded d D`) preserves every `P_r` and induces a Poisson derivation on
   `P_0`.
2. **Unique extension of Poisson derivations and locally nilpotent derivations from `P_0` to `P`**:
   over a characteristic-zero field `K` with `[Nontrivial σ]` and `1 ≤ d`, every Poisson derivation
   of the `d`-th Veronese subalgebra `P_0` extends uniquely to a `d`-graded Poisson derivation of
   `FreePoissonAlgebra K σ` (`FreePoissonAlgebra.extendVeronesePoissonDerivation`,
   `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension`), and preserves local
   nilpotency (`FreePoissonAlgebra.poisson_isLocallyNilpotent_of_veronese`,
   `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension`).
3. **Sharpness counterexample (`n = 1`) and non-vacuity witness (`Fin 2`, `ℚ`)**:
   when `[Unique σ]` and `2 ≤ d`, `FreePoissonAlgebra K σ ≃ₐ[K] K[X]` with zero Poisson bracket
   and `P_0 ≃ₐ[K] K[X^d]`, yielding a locally nilpotent Poisson derivation of `P_0` (`X^d ↦ 1`)
   that extends to no derivation of `P`
   (`FreePoissonAlgebra.exists_veronese_poissonDerivation_not_extendable_of_unique`). On
   `FreePoissonAlgebra ℚ (Fin 2)`, the shear derivation `x_0 ↦ x_1, x_1 ↦ 0`
   (`FreePoissonAlgebra.shearDerivationRatFinTwo`) gives an explicit nonzero locally nilpotent
   `d`-graded Poisson derivation restricting nontrivially to the `2`-nd Veronese subalgebra.

## Main declarations

- `FreePoissonAlgebra.modSubmodule`, `FreePoissonAlgebra.modSubmodule_eq_iSup`,
  `FreePoissonAlgebra.mem_modSubmodule_iff`, `FreePoissonAlgebra.mem_modSubmodule_of_mem`,
  `FreePoissonAlgebra.of_mem_modSubmodule_one`,
  `FreePoissonAlgebra.instGradedMonoidModSubmodule`,
  `FreePoissonAlgebra.instGradedAlgebraModSubmodule`,
  `FreePoissonAlgebra.mul_mem_modSubmodule`, `FreePoissonAlgebra.bracket_mem_modSubmodule`,
  `FreePoissonAlgebra.mem_veroneseSubalgebra_iff_mem_modSubmodule_zero`,
  `FreePoissonAlgebra.equivMvPolynomial_mem_weightedModSubmodule_iff`.
- `FreePoissonAlgebra.IsModGraded`, `FreePoissonAlgebra.isModGraded_def`,
  `FreePoissonAlgebra.isModGraded_iff`, `FreePoissonAlgebra.IsModGraded.apply_mem_modSubmodule`,
  `FreePoissonAlgebra.isModGraded_iff_forall_mem_modSubmodule`,
  `FreePoissonAlgebra.IsModGraded.apply_mem_veroneseSubalgebra`,
  `FreePoissonAlgebra.IsModGraded.isPoissonDerivation_restrictSubalgebra`,
  `FreePoissonAlgebra.equivMvPolynomial_isModGraded_iff`.
- `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension`,
  `FreePoissonAlgebra.extendVeronesePoissonDerivation`,
  `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension_fin`,
  `FreePoissonAlgebra.exists_veronese_poissonDerivation_not_extendable_of_unique`,
  `FreePoissonAlgebra.poisson_isLocallyNilpotent_of_veronese`,
  `FreePoissonAlgebra.poisson_isLocallyNilpotent_of_extends_veronese`,
  `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension`,
  `FreePoissonAlgebra.extendVeronesePoissonDerivation_isLocallyNilpotent`,
  `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension_fin`.
- `FreePoissonAlgebra.shearDerivationRatFinTwo`,
  `FreePoissonAlgebra.shearDerivationRatFinTwo_isPoissonDerivation`,
  `FreePoissonAlgebra.shearDerivationRatFinTwo_isModGraded`,
  `FreePoissonAlgebra.shearDerivationRatFinTwo_isLocallyNilpotent`,
  `FreePoissonAlgebra.shearDerivationRatFinTwo_veronese_two_witness`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Equation (7) (`main.tex:253`): `FreePoissonAlgebra.modSubmodule`,
  `FreePoissonAlgebra.instGradedAlgebraModSubmodule`, `FreePoissonAlgebra.mul_mem_modSubmodule`,
  `FreePoissonAlgebra.bracket_mem_modSubmodule`, `FreePoissonAlgebra.IsModGraded`.
- Lemma 2 (`main.tex:332`): `FreePoissonAlgebra.IsModGraded.isPoissonDerivation_restrictSubalgebra`,
  `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension`,
  `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension_fin`,
  `FreePoissonAlgebra.exists_veronese_poissonDerivation_not_extendable_of_unique`.
- Lemma 3 (`main.tex:413`): `FreePoissonAlgebra.poisson_isLocallyNilpotent_of_veronese`,
  `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension`,
  `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension_fin`.

## Formalization Notes

- Section 3 of `arXiv:2307.07823v1` (`main.tex:280`) places a standing characteristic-zero
  assumption on `K` and states Lemma 2 (`main.tex:332`) and Lemma 3 (`main.tex:413`) without
  repeating the `n ≥ 2` (`main.tex:86,358`) and `d ≥ 2` hypotheses from the abstract and
  introduction. Here Lemma 2 and Lemma 3 require `[CharZero K]`, `[Nontrivial σ]` (`n ≥ 2`), and
  `1 ≤ d` (generalizing `2 ≤ d`); and `n = 1` (`[Unique σ]`, `2 ≤ d`) is explicitly refuted by
  `FreePoissonAlgebra.exists_veronese_poissonDerivation_not_extendable_of_unique`.
-/

public section

namespace Papers.arxiv_2307_07823

open scoped DirectSum nonZeroDivisors

/-! ### 1. Mod-`d` grading and `d`-graded Poisson derivations -/

namespace FreePoissonAlgebra

open _root_.FreePoissonAlgebra

section PrivateHelpers

private lemma isPoissonDerivation_of_eq_on_generators {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket)
    (S : Derivation R P P) {s : Set P} (hs : Algebra.adjoin R s = ⊤)
    (hgen : ∀ x ∈ s, ∀ y ∈ s, S (B x y) = B (S x) y + B x (S y)) :
    S.IsPoissonDerivation B := by
  let Δ : P → P → P := fun f g ↦ S (B f g) - B (S f) g - B f (S g)
  have hΔ_right : ∀ x ∈ s, ∀ g : P, Δ x g = 0 := fun x hx g ↦ by
    induction (hs ▸ Algebra.mem_top : g ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
    | mem y hy => simp only [Δ, hgen x hx y hy, sub_sub, add_comm, sub_self]
    | algebraMap r =>
      simp only [Δ, hB.apply_algebraMap_right, S.map_algebraMap, map_zero, sub_self]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hadd : Δ x (g₁ + g₂) = Δ x g₁ + Δ x g₂ := by simp only [Δ, map_add]; ring
      rw [hadd, ih₁, ih₂, add_zero]
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have hmul : Δ x (g₁ * g₂) = g₁ * Δ x g₂ + g₂ * Δ x g₁ := by
        simp only [Δ, hB.leibniz_right, map_add, S.leibniz, smul_eq_mul]; ring
      rw [hmul, ih₁, ih₂, mul_zero, mul_zero, add_zero]
  rw [Derivation.isPoissonDerivation_iff]
  intro f g
  have hΔ_left : Δ f g = 0 := by
    induction (hs ▸ Algebra.mem_top : f ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
    | mem x hx => exact hΔ_right x hx g
    | algebraMap r =>
      simp only [Δ, hB.apply_algebraMap_left, S.map_algebraMap, map_zero, LinearMap.zero_apply,
        sub_self]
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      have hadd : Δ (f₁ + f₂) g = Δ f₁ g + Δ f₂ g := by
        simp only [Δ, map_add, LinearMap.add_apply]; ring
      rw [hadd, ih₁, ih₂, add_zero]
    | mul f₁ f₂ _ _ ih₁ ih₂ =>
      have hmul : Δ (f₁ * f₂) g = f₁ * Δ f₂ g + f₂ * Δ f₁ g := by
        simp only [Δ, hB.leibniz_left, map_add, LinearMap.add_apply, S.leibniz, smul_eq_mul]; ring
      rw [hmul, ih₁, ih₂, mul_zero, mul_zero, add_zero]
  exact sub_eq_zero.mp (by simpa only [Δ, sub_sub] using hΔ_left)

private lemma bracket_pow_left {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (n : ℕ) (x y : P) :
    B (x ^ n) y = n • (x ^ (n - 1) * B x y) := by
  induction n with
  | zero => simp [hB.apply_one_left]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hxp : x * x ^ (n - 1) = x ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
      rw [pow_succ', hB.leibniz_left, ih, mul_smul_comm, ← mul_assoc, hxp,
        Nat.add_sub_cancel, succ_nsmul, mul_comm (B x y) (x ^ n)]

private lemma bracket_pow_right {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) (n : ℕ) (x y : P) :
    B x (y ^ n) = n • (y ^ (n - 1) * B x y) := by
  rw [hB.skew x (y ^ n), bracket_pow_left hB n y x, hB.skew y x, mul_neg, smul_neg, neg_neg]

end PrivateHelpers

section ModGrading

variable (R σ : Type*) [CommRing R]

/-- The `r`-th homogeneous component of the mod-`d` grading on `FreePoissonAlgebra R σ`, defined
as the coarsening of `FreePoissonAlgebra.homogeneousSubmodule R σ` along `ℕ →+ ZMod d`. -/
@[expose]
noncomputable def modSubmodule (d : ℕ) (r : ZMod d) : Submodule R (FreePoissonAlgebra R σ) :=
  TauCeti.coarsenGrading (homogeneousSubmodule R σ) (Nat.castAddMonoidHom (ZMod d)) r

/-- The mod-`d` homogeneous component `modSubmodule R σ d r` equals the supremum of all
standard homogeneous components `homogeneousSubmodule R σ n` with `(n : ZMod d) = r`. -/
theorem modSubmodule_eq_iSup (d : ℕ) (r : ZMod d) :
    modSubmodule R σ d r =
      ⨆ (n : ℕ) (_ : (n : ZMod d) = r), homogeneousSubmodule R σ n := by
  exact TauCeti.coarsenGrading_apply
    (homogeneousSubmodule R σ) (Nat.castAddMonoidHom (ZMod d)) r

variable {R σ}

@[elab_as_elim]
private lemma modSubmodule_induction {d : ℕ} {r : ZMod d}
    {motive : FreePoissonAlgebra R σ → Prop} {a : FreePoissonAlgebra R σ}
    (ha : a ∈ modSubmodule R σ d r)
    (mem : ∀ n : ℕ, (n : ZMod d) = r → ∀ x ∈ homogeneousSubmodule R σ n, motive x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive a :=
  TauCeti.coarsenGrading_induction ha
    (fun n hn ↦ mem n (by simpa only [Nat.coe_castAddMonoidHom] using hn)) zero add

/-- An element of `FreePoissonAlgebra R σ` lies in `modSubmodule R σ d r` if and only if its
standard homogeneous components outside the residue class `r : ZMod d` all vanish. -/
theorem mem_modSubmodule_iff {d : ℕ} {r : ZMod d} {a : FreePoissonAlgebra R σ} :
    a ∈ modSubmodule R σ d r ↔
      ∀ n : ℕ, (n : ZMod d) ≠ r →
        (DirectSum.decompose (homogeneousSubmodule R σ) a n : FreePoissonAlgebra R σ) = 0 := by
  exact TauCeti.mem_coarsenGrading_iff
    (homogeneousSubmodule R σ) (Nat.castAddMonoidHom (ZMod d))

/-- Every standard homogeneous element of degree `n` belongs to `modSubmodule R σ d (n : ZMod d)`.
-/
theorem mem_modSubmodule_of_mem {d n : ℕ} {a : FreePoissonAlgebra R σ}
    (ha : a ∈ homogeneousSubmodule R σ n) :
    a ∈ modSubmodule R σ d (n : ZMod d) :=
  TauCeti.mem_coarsenGrading_of_mem (Nat.castAddMonoidHom (ZMod d)) ha

/-- Every canonical generator `of R i` belongs to `modSubmodule R σ d 1`. -/
theorem of_mem_modSubmodule_one {d : ℕ} (i : σ) :
    of R i ∈ modSubmodule R σ d 1 := by
  simpa only [Nat.cast_one] using
    mem_modSubmodule_of_mem (d := d) (of_mem_homogeneousSubmodule_one (R := R) i)

/-- Multiplicative `SetLike.GradedMonoid` structure on `FreePoissonAlgebra.modSubmodule R σ d`. -/
instance instGradedMonoidModSubmodule (d : ℕ) :
    SetLike.GradedMonoid (modSubmodule R σ d) := by
  exact inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.coarsenGrading (homogeneousSubmodule R σ) (Nat.castAddMonoidHom (ZMod d))))

/-- Internal `ZMod d`-graded algebra structure on `FreePoissonAlgebra R σ`. -/
noncomputable instance instGradedAlgebraModSubmodule (d : ℕ) :
    GradedAlgebra (modSubmodule R σ d) :=
  let decomp : DirectSum.Decomposition (modSubmodule R σ d) := by
    exact inferInstanceAs (DirectSum.Decomposition
      (TauCeti.coarsenGrading (homogeneousSubmodule R σ) (Nat.castAddMonoidHom (ZMod d))))
  { instGradedMonoidModSubmodule d, decomp with }

/-- Multiplication in `FreePoissonAlgebra R σ` respects the mod-`d` grading: `P_i P_j ⊆ P_{i + j}`.
-/
theorem mul_mem_modSubmodule {d : ℕ} {i j : ZMod d} {a b : FreePoissonAlgebra R σ}
    (ha : a ∈ modSubmodule R σ d i) (hb : b ∈ modSubmodule R σ d j) :
    a * b ∈ modSubmodule R σ d (i + j) :=
  SetLike.GradedMul.mul_mem ha hb

/-- The Poisson bracket on `FreePoissonAlgebra R σ` respects the mod-`d` grading:
`{P_i, P_j} ⊆ P_{i + j}`. -/
theorem bracket_mem_modSubmodule {d : ℕ} {i j : ZMod d} {a b : FreePoissonAlgebra R σ}
    (ha : a ∈ modSubmodule R σ d i) (hb : b ∈ modSubmodule R σ d j) :
    bracket R σ a b ∈ modSubmodule R σ d (i + j) := by
  refine modSubmodule_induction
    (motive := fun x ↦ bracket R σ x b ∈ modSubmodule R σ d (i + j)) ha
    (fun m hm x hx ↦ ?_) (by simp) fun x₁ x₂ h₁ h₂ ↦ by
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂
  refine modSubmodule_induction
    (motive := fun y ↦ bracket R σ x y ∈ modSubmodule R σ d (i + j)) hb
    (fun n hn y hy ↦ ?_) (by simp) fun y₁ y₂ h₁ h₂ ↦ by
      rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  have hcast : ((m + n : ℕ) : ZMod d) = i + j := by rw [Nat.cast_add, hm, hn]
  exact hcast ▸ mem_modSubmodule_of_mem (bracket_mem_homogeneousSubmodule hx hy)

/-- An element of `FreePoissonAlgebra R σ` belongs to the `d`-th Veronese subalgebra if and only
if it belongs to the degree-`0` piece `modSubmodule R σ d 0`. -/
theorem mem_veroneseSubalgebra_iff_mem_modSubmodule_zero {d : ℕ} {a : FreePoissonAlgebra R σ} :
    a ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d ↔
      a ∈ modSubmodule R σ d 0 := by
  rw [GradedAlgebra.mem_veroneseSubalgebra_iff, mem_modSubmodule_iff]
  refine forall_congr' fun n ↦ ?_
  rw [ne_eq, ZMod.natCast_eq_zero_iff]

end ModGrading

section WeightedModBridge

variable (K σ : Type*) [Field K]

/-- Over a field `K`, `equivMvPolynomial K σ` identifies `modSubmodule K σ d r` with
`MvPolynomial.weightedModSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ) d r`. -/
theorem equivMvPolynomial_mem_weightedModSubmodule_iff (d : ℕ) (r : ZMod d)
    (a : FreePoissonAlgebra K σ) :
    equivMvPolynomial K σ a ∈
        weightedModSubmodule K (FreeLieAlgebra.homogeneousBasisWeight K σ) d r ↔
      a ∈ modSubmodule K σ d r := by
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let e := equivMvPolynomial K σ
  have hwt_mod : ∀ (m : FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ),
      Finsupp.weight (fun j ↦ (w j : ZMod d)) m = ((Finsupp.weight w m : ℕ) : ZMod d) := fun m ↦ by
    simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_mul]
  constructor
  · intro hp
    obtain ⟨p, rfl⟩ : ∃ p, e.symm p = a := ⟨e a, e.symm_apply_apply a⟩
    change e (e.symm p) ∈ weightedModSubmodule K w d r at hp
    rw [e.apply_symm_apply, MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
    induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ hp' hq' => rw [map_add]; exact Submodule.add_mem _ hp' hq'
    | monomial m c hm =>
      have hmn : MvPolynomial.monomial m c ∈
          MvPolynomial.weightedHomogeneousSubmodule K w (Finsupp.weight w m) :=
        MvPolynomial.isWeightedHomogeneous_monomial w m c rfl
      have ha_hom : e.symm (MvPolynomial.monomial m c) ∈
          homogeneousSubmodule K σ (Finsupp.weight w m) :=
        (equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff K σ (Finsupp.weight w m) _).mp <| by
          dsimp only [e, w]
          simpa only [AlgEquiv.apply_symm_apply] using hmn
      have hcast : ((Finsupp.weight w m : ℕ) : ZMod d) = r := (hwt_mod m).symm.trans hm
      exact hcast ▸ mem_modSubmodule_of_mem ha_hom
  · intro ha
    refine modSubmodule_induction
      (motive := fun x ↦ e x ∈ weightedModSubmodule K w d r) ha
      (fun n hn x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _) fun x y hx' hy' ↦ by
        rw [map_add]; exact Submodule.add_mem _ hx' hy'
    have hx_mv : e x ∈ MvPolynomial.weightedHomogeneousSubmodule K w n :=
      (equivMvPolynomial_mem_weightedHomogeneousSubmodule_iff K σ n x).mpr hx
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hx_mv ⊢
    intro m hm
    rw [hwt_mod m, hx_mv hm, hn]

end WeightedModBridge

section ModGradedDerivation

variable {R σ : Type*} [CommRing R]

/-- A `K`-derivation `D` of `FreePoissonAlgebra R σ` is `d`-graded if it sends every canonical
generator `of R i` into the degree-`1` mod-`d` component `modSubmodule R σ d 1`. -/
def IsModGraded (d : ℕ) (D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)) :
    Prop :=
  ∀ i : σ, D (of R i) ∈ modSubmodule R σ d 1

/-- Definitional unfolding of `FreePoissonAlgebra.IsModGraded`. -/
theorem isModGraded_def (d : ℕ)
    (D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)) :
    IsModGraded d D = ∀ i : σ, D (of R i) ∈ modSubmodule R σ d 1 := by
  rfl

/-- Characterization of `FreePoissonAlgebra.IsModGraded`: `D` is `d`-graded if and only if
`D (of R i) ∈ modSubmodule R σ d 1` for every generator `i : σ`. -/
@[simp, grind =]
theorem isModGraded_iff (d : ℕ)
    (D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)) :
    IsModGraded d D ↔ ∀ i : σ, D (of R i) ∈ modSubmodule R σ d 1 := by
  exact Iff.rfl

private lemma IsModGraded.apply_ι_word_mem_modSubmodule {d : ℕ}
    {D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)}
    (hD : D.IsPoissonDerivation (bracket R σ)) (hgr : IsModGraded d D) (w : FreeMagma σ) :
    D (SymmetricAlgebra.ι R (FreeLieAlgebra R σ) (TauCeti.FreeLieAlgebra.word R w)) ∈
      modSubmodule R σ d (w.length : ZMod d) := by
  induction w with
  | ih1 i =>
    rw [TauCeti.FreeLieAlgebra.word_of, ← of_def, FreeMagma.length, Nat.cast_one]
    exact hgr i
  | ih2 u v ihu ihv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
    change D (bracket R σ _ _) ∈ _
    rw [(Derivation.isPoissonDerivation_iff _ _).mp hD]
    have hlen : ((u * v).length : ZMod d) = (u.length : ZMod d) + (v.length : ZMod d) := by
      simp [FreeMagma.length]
    rw [hlen]
    exact Submodule.add_mem _
      (bracket_mem_modSubmodule ihu (mem_modSubmodule_of_mem
        (ι_mem_homogeneousSubmodule (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R v))))
      (bracket_mem_modSubmodule
        (mem_modSubmodule_of_mem
          (ι_mem_homogeneousSubmodule (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R u)))
        ihv)

/-- Every `d`-graded Poisson derivation preserves every mod-`d` homogeneous component
`modSubmodule R σ d r`. -/
theorem IsModGraded.apply_mem_modSubmodule {d : ℕ}
    {D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)}
    (hgr : IsModGraded d D) (hD : D.IsPoissonDerivation (bracket R σ)) {r : ZMod d}
    {a : FreePoissonAlgebra R σ} (ha : a ∈ modSubmodule R σ d r) :
    D a ∈ modSubmodule R σ d r := by
  refine modSubmodule_induction
    (motive := fun x ↦ D x ∈ modSubmodule R σ d r) ha
    (fun n hn x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _) fun x y hx hy ↦ by
      rw [map_add]; exact Submodule.add_mem _ hx hy
  rw [homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    have hprod : ∀ l : List (FreeMagma σ),
        D (l.map fun w ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w)).prod ∈
          modSubmodule R σ d ((l.map FreeMagma.length).sum : ZMod d) := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, List.prod_nil, D.map_one_eq_zero, zero_mem]
      | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons, D.leibniz, smul_eq_mul, List.sum_cons,
          Nat.cast_add]
        have hws_mem : (ws.map fun u ↦ SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R u)).prod ∈
            modSubmodule R σ d ((ws.map FreeMagma.length).sum : ZMod d) :=
          mem_modSubmodule_of_mem <| by
            rw [homogeneousSubmodule_def]
            exact Submodule.subset_span ⟨ws, rfl, rfl⟩
        have hw_mem : SymmetricAlgebra.ι R (FreeLieAlgebra R σ)
            (TauCeti.FreeLieAlgebra.word R w) ∈
            modSubmodule R σ d (w.length : ZMod d) :=
          mem_modSubmodule_of_mem
            (ι_mem_homogeneousSubmodule (TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R w))
        exact Submodule.add_mem _ (mul_mem_modSubmodule hw_mem ih)
          (add_comm (w.length : ZMod d) _ ▸
            mul_mem_modSubmodule hws_mem (hgr.apply_ι_word_mem_modSubmodule hD w))
    rw [← hn, ← hl]
    exact hprod l
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [D.map_smul]; exact Submodule.smul_mem _ c hx

/-- A Poisson derivation `D` of `FreePoissonAlgebra R σ` is `d`-graded if and only if it preserves
every mod-`d` homogeneous component `modSubmodule R σ d r`. -/
theorem isModGraded_iff_forall_mem_modSubmodule {d : ℕ}
    {D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)}
    (hD : D.IsPoissonDerivation (bracket R σ)) :
    IsModGraded d D ↔
      ∀ (r : ZMod d) (a : FreePoissonAlgebra R σ),
        a ∈ modSubmodule R σ d r → D a ∈ modSubmodule R σ d r :=
  ⟨fun hgr _ _ ha ↦ hgr.apply_mem_modSubmodule hD ha,
    fun h i ↦ h 1 (of R i) (of_mem_modSubmodule_one i)⟩

/-- Every `d`-graded Poisson derivation preserves the `d`-th Veronese subalgebra of
`FreePoissonAlgebra R σ`. -/
theorem IsModGraded.apply_mem_veroneseSubalgebra {d : ℕ}
    {D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)}
    (hgr : IsModGraded d D) (hD : D.IsPoissonDerivation (bracket R σ))
    {a : FreePoissonAlgebra R σ}
    (ha : a ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d) :
    D a ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d := by
  rw [mem_veroneseSubalgebra_iff_mem_modSubmodule_zero] at ha ⊢
  exact hgr.apply_mem_modSubmodule hD ha

/-- Every `d`-graded Poisson derivation `D` of `FreePoissonAlgebra R σ` restricts to a Poisson
derivation of the `d`-th Veronese subalgebra `(P_0, veroneseBracket R σ d)`. -/
theorem IsModGraded.isPoissonDerivation_restrictSubalgebra {d : ℕ}
    {D : Derivation R (FreePoissonAlgebra R σ) (FreePoissonAlgebra R σ)}
    (hgr : IsModGraded d D) (hD : D.IsPoissonDerivation (bracket R σ)) :
    (derivationRestrictSubalgebra D
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule R σ) d)
      (fun _ ha ↦ hgr.apply_mem_veroneseSubalgebra hD ha)).IsPoissonDerivation
      (veroneseBracket R σ d) := by
  rw [Derivation.isPoissonDerivation_iff]
  intro f g
  apply Subtype.ext
  simp only [Subalgebra.coe_add, coe_derivationRestrictSubalgebra_apply,
    coe_veroneseBracket_apply]
  exact (Derivation.isPoissonDerivation_iff (bracket R σ) D).mp hD f.1 g.1

/-- Over a field `K`, a Poisson derivation `D` of `FreePoissonAlgebra K σ` is `d`-graded if and
only if its transport along `equivMvPolynomial K σ` is `d`-graded in the sense of
`IsModGradedDerivation`. -/
theorem equivMvPolynomial_isModGraded_iff {K σ : Type*} [Field K] {d : ℕ}
    {D : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ)}
    (hD : D.IsPoissonDerivation (bracket K σ)) :
    IsModGraded d D ↔
      IsModGradedDerivation (FreeLieAlgebra.homogeneousBasisWeight K σ) d
        (derivationEquivCongr (equivMvPolynomial K σ) D) := by
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  rw [isModGraded_iff, isModGradedDerivation_iff]
  constructor
  · intro hgr idx
    have hidx : SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
        (FreeLieAlgebra.homogeneousBasis K σ idx) ∈
        modSubmodule K σ d (w idx : ZMod d) :=
      mem_modSubmodule_of_mem
        (ι_mem_homogeneousSubmodule
          (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx))
    have hDidx := (IsModGraded.apply_mem_modSubmodule hgr hD) hidx
    rw [derivationEquivCongr_apply, equivMvPolynomial_symm_X]
    exact (equivMvPolynomial_mem_weightedModSubmodule_iff K σ d (w idx : ZMod d) _).mpr hDidx
  · intro hmv i
    have h1 := hmv (Sum.inl i)
    rw [derivationEquivCongr_apply, equivMvPolynomial_symm_X_inl,
      FreeLieAlgebra.homogeneousBasisWeight_inl, Nat.cast_one] at h1
    exact (equivMvPolynomial_mem_weightedModSubmodule_iff K σ d 1 (D (of K i))).mp h1

end ModGradedDerivation

/-! ### 2. Extension of Poisson derivations from `P_0` to `P` and sharpness -/

section Lemma2

private lemma derivation_eq_of_eq_on_veronese
    {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
    {S₁ S₂ : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ)}
    (h₁ : ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d, S₁ f.1 = (D f).1)
    (h₂ : ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d, S₂ f.1 = (D f).1) :
    S₁ = S₂ := by
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let e := equivMvPolynomial K σ
  let eV := veroneseEquivMvPolynomial K σ d
  let D_mv := derivationEquivCongr eV D
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne σ
  have hne : (Sum.inl i₁ : FreeLieAlgebra.HomogeneousBasisIndex K σ) ≠ Sum.inl i₂ :=
    fun h ↦ hi (Sum.inl.inj h)
  have hw₁ : w (Sum.inl i₁) = 1 := FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₁
  have hw₂ : w (Sum.inl i₂) = 1 := FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₂
  have lift_eq : ∀ S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ),
      (∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d, S f.1 = (D f).1) →
      derivationEquivCongr e S =
        extendWeightedVeroneseDerivation hd hne hw₁ hw₂ D_mv := fun S hS ↦ by
    refine extendWeightedVeroneseDerivation_unique hd hne hw₁ hw₂ D_mv fun g ↦ ?_
    rw [derivationEquivCongr_apply, ← coe_veroneseEquivMvPolynomial_symm_apply K σ d g,
      hS (eV.symm g), derivationEquivCongr_apply,
      ← coe_veroneseEquivMvPolynomial_apply K σ d (D (eV.symm g))]
  rw [← derivationEquivCongr_symm_equivCongr e S₁,
    ← derivationEquivCongr_symm_equivCongr e S₂, lift_eq S₁ h₁, lift_eq S₂ h₂]

private lemma exists_derivation_extension_of_veronese
    {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)) :
    ∃ S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ),
      IsModGraded d S ∧
        ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d, S f.1 = (D f).1 := by
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let e := equivMvPolynomial K σ
  let eV := veroneseEquivMvPolynomial K σ d
  let D_mv := derivationEquivCongr eV D
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne σ
  have hne : (Sum.inl i₁ : FreeLieAlgebra.HomogeneousBasisIndex K σ) ≠ Sum.inl i₂ :=
    fun h ↦ hi (Sum.inl.inj h)
  have hw₁ : w (Sum.inl i₁) = 1 := FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₁
  have hw₂ : w (Sum.inl i₂) = 1 := FreeLieAlgebra.homogeneousBasisWeight_inl K σ i₂
  obtain ⟨S_mv, ⟨hS_mv_gr, hS_mv_ext⟩, _⟩ :=
    existsUnique_isModGradedDerivation_weightedVeronese hd hne hw₁ hw₂ D_mv
  let S := derivationEquivCongr e.symm S_mv
  refine ⟨S, fun i ↦ ?_, fun f ↦ ?_⟩
  · have h1 := (isModGradedDerivation_iff w d S_mv).mp hS_mv_gr (Sum.inl i)
    dsimp only [w] at h1
    rw [FreeLieAlgebra.homogeneousBasisWeight_inl, Nat.cast_one] at h1
    have hSe : e (S (of K i)) = S_mv (MvPolynomial.X (Sum.inl i)) := by
      change e (e.symm (S_mv (e (of K i)))) = _
      rw [e.apply_symm_apply, equivMvPolynomial_of]
    rw [← equivMvPolynomial_mem_weightedModSubmodule_iff, hSe]
    exact h1
  · have hf_eq : (eV f : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) = e f.1 :=
      coe_veroneseEquivMvPolynomial_apply K σ d f
    have hD_mv : (D_mv (eV f)).1 = e (D f).1 := by
      rw [derivationEquivCongr_apply, eV.symm_apply_apply, coe_veroneseEquivMvPolynomial_apply]
    change e.symm (S_mv (e f.1)) = (D f).1
    rw [← hf_eq, hS_mv_ext (eV f), hD_mv, e.symm_apply_apply]

private lemma isPoissonDerivation_of_extends_veronese
    {K σ : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K σ d))
    (S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ))
    (hExt : ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
      S f.1 = (D f).1) :
    S.IsPoissonDerivation (bracket K σ) := by
  let b : FreeLieAlgebra.HomogeneousBasisIndex K σ → FreePoissonAlgebra K σ :=
    fun idx ↦ SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (FreeLieAlgebra.homogeneousBasis K σ idx)
  have hb_ne : ∀ idx, b idx ≠ 0 := fun idx h0 ↦ by
    have hX := congrArg (equivMvPolynomial K σ) h0
    rw [equivMvPolynomial_ι_homogeneousBasis, map_zero] at hX
    exact MvPolynomial.X_ne_zero idx hX
  have hb_gen : Algebra.adjoin K (Set.range b) = ⊤ :=
    SymmetricAlgebra.adjoin_range_ι_comp_eq_top_of_span_eq_top
      (FreeLieAlgebra.homogeneousBasis K σ) (FreeLieAlgebra.homogeneousBasis K σ).span_eq
  have hb_pow_mem : ∀ idx, (b idx) ^ d ∈
      GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := fun idx ↦ by
    have h1 : b idx ∈ homogeneousSubmodule K σ (FreeLieAlgebra.homogeneousBasisWeight K σ idx) :=
      ι_mem_homogeneousSubmodule (FreeLieAlgebra.homogeneousBasis_mem_homogeneousSubmodule K σ idx)
    have hpow : (b idx) ^ d ∈
        homogeneousSubmodule K σ (d * FreeLieAlgebra.homogeneousBasisWeight K σ idx) := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded d h1
    exact GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d _) hpow
  refine isPoissonDerivation_of_eq_on_generators (isPoissonBracket_bracket K σ) S hb_gen ?_
  rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
  let u : FreePoissonAlgebra K σ := b α
  let v : FreePoissonAlgebra K σ := b β
  let B := bracket K σ
  have hB : B.IsPoissonBracket := isPoissonBracket_bracket K σ
  let ud : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := ⟨u ^ d, hb_pow_mem α⟩
  let vd : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := ⟨v ^ d, hb_pow_mem β⟩
  have hS_ver : S (B (u ^ d) (v ^ d)) = B (S (u ^ d)) (v ^ d) + B (u ^ d) (S (v ^ d)) := by
    have hcoe := congrArg Subtype.val
      ((Derivation.isPoissonDerivation_iff (veroneseBracket K σ d) D).mp hD ud vd)
    simp only [Subalgebra.coe_add, coe_veroneseBracket_apply] at hcoe
    rw [← hExt (veroneseBracket K σ d ud vd), coe_veroneseBracket_apply, ← hExt ud,
      ← hExt vd] at hcoe
    exact hcoe
  rcases eq_or_ne d 1 with rfl | hd1
  · simpa only [pow_one] using hS_ver
  · have hdsub : d - 1 - 1 = d - 2 := by omega
    have hpow_uv : B (u ^ d) (v ^ d) =
        (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) * B u v := by
      rw [bracket_pow_left hB d u (v ^ d), bracket_pow_right hB d u v, mul_smul_comm, smul_smul,
        nsmul_eq_mul, Nat.cast_mul]; ring
    have hpow_um : B (u ^ (d - 1)) (v ^ d) =
        ((d : FreePoissonAlgebra K σ) - 1) * (d : FreePoissonAlgebra K σ) *
          u ^ (d - 2) * v ^ (d - 1) * B u v := by
      rw [bracket_pow_left hB (d - 1) u (v ^ d), bracket_pow_right hB d u v, mul_smul_comm,
        smul_smul, hdsub, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pred (by omega : 0 < d)]; ring
    have hpow_vm : B (u ^ d) (v ^ (d - 1)) =
        (d : FreePoissonAlgebra K σ) * ((d : FreePoissonAlgebra K σ) - 1) *
          u ^ (d - 1) * v ^ (d - 2) * B u v := by
      rw [bracket_pow_left hB d u (v ^ (d - 1)), bracket_pow_right hB (d - 1) u v,
        mul_smul_comm, smul_smul, hdsub, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_pred (by omega : 0 < d)]; ring
    have hS_d2 : S ((d : FreePoissonAlgebra K σ) ^ 2) = 0 := by
      rw [S.leibniz_pow, S.map_natCast, smul_zero, smul_zero]
    have hlhs : S (B (u ^ d) (v ^ d)) =
        (d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 2) * S u * v ^ (d - 1) * B u v +
          (d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 1) * v ^ (d - 2) * S v * B u v +
          (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) * S (B u v) := by
      rw [hpow_uv, S.leibniz, smul_eq_mul, smul_eq_mul, S.leibniz, smul_eq_mul, smul_eq_mul,
        S.leibniz, smul_eq_mul, smul_eq_mul, hS_d2, mul_zero, add_zero, S.leibniz_pow,
        S.leibniz_pow, hdsub, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
        Nat.cast_pred (by omega : 0 < d)]; ring
    have hrhs : B (S (u ^ d)) (v ^ d) + B (u ^ d) (S (v ^ d)) =
        (d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 2) * S u * v ^ (d - 1) * B u v +
          (d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 1) * v ^ (d - 2) * S v * B u v +
          (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) *
            (B (S u) v + B u (S v)) := by
      rw [S.leibniz_pow, S.leibniz_pow, ← Nat.cast_smul_eq_nsmul K d,
        ← Nat.cast_smul_eq_nsmul K d, smul_eq_mul, smul_eq_mul]
      change B ((d : K) • (u ^ (d - 1) * S u)) (v ^ d) +
          B (u ^ d) ((d : K) • (v ^ (d - 1) * S v)) = _
      rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, map_smul,
        hB.leibniz_left, hB.leibniz_right, bracket_pow_right hB d (S u) v,
        bracket_pow_left hB d u (S v), hpow_um, hpow_vm, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Algebra.smul_def, map_natCast]
      ring
    rw [hlhs, hrhs] at hS_ver
    have hcancel_add :
        (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) * S (B u v) =
          (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) *
            (B (S u) v + B u (S v)) := by
      have hsub := congrArg (· -
        ((d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 2) * S u * v ^ (d - 1) * B u v +
          (d : FreePoissonAlgebra K σ) ^ 2 * (d - 1 : FreePoissonAlgebra K σ) *
            u ^ (d - 1) * v ^ (d - 2) * S v * B u v)) hS_ver
      simpa only [add_sub_cancel_left] using hsub
    have hfac_ne : (d : FreePoissonAlgebra K σ) ^ 2 * u ^ (d - 1) * v ^ (d - 1) ≠ 0 := by
      have hd_ne : (d : FreePoissonAlgebra K σ) ≠ 0 := by
        rw [← map_natCast (algebraMap K (FreePoissonAlgebra K σ)) d]
        exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr (Nat.cast_ne_zero.mpr (by omega))
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_ne) (pow_ne_zero _ (hb_ne α)))
        (pow_ne_zero _ (hb_ne β))
    exact mul_left_cancel₀ hfac_ne hcancel_add

/-- **Lemma 2**: over a characteristic-zero field `K`, if `[Nontrivial σ]` and
`1 ≤ d`, every Poisson derivation `D` of the `d`-th Veronese subalgebra
`GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d` extends uniquely to a `d`-graded
Poisson derivation `S` of `FreePoissonAlgebra K σ`. -/
theorem existsUnique_modGraded_poissonDerivation_extension
    {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K σ d)) :
    ∃! S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ),
      S.IsPoissonDerivation (bracket K σ) ∧ IsModGraded d S ∧
        ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
          S f.1 = (D f).1 := by
  obtain ⟨S, hS_gr, hS_ext⟩ := exists_derivation_extension_of_veronese hd D
  exact ⟨S, ⟨isPoissonDerivation_of_extends_veronese hd D hD S hS_ext, hS_gr, hS_ext⟩,
    fun _ ⟨_, _, hS'_ext⟩ ↦ derivation_eq_of_eq_on_veronese hd D hS'_ext hS_ext⟩

section ExtendVeroneseAPI

variable {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
  (D : Derivation K
    (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
    (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
  (hD : D.IsPoissonDerivation (veroneseBracket K σ d))

/-- The canonical unique `d`-graded Poisson derivation of `FreePoissonAlgebra K σ` extending a
Poisson derivation `D` of the `d`-th Veronese subalgebra (`[CharZero K]`, `[Nontrivial σ]`,
`1 ≤ d`). -/
noncomputable def extendVeronesePoissonDerivation :
    Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ) :=
  (existsUnique_modGraded_poissonDerivation_extension hd D hD).choose

/-- Definitional unfolding of `FreePoissonAlgebra.extendVeronesePoissonDerivation`. -/
theorem extendVeronesePoissonDerivation_def :
    extendVeronesePoissonDerivation hd D hD =
      (existsUnique_modGraded_poissonDerivation_extension hd D hD).choose := by
  rfl

/-- `extendVeronesePoissonDerivation hd D hD` agrees with `D` on the `d`-th Veronese subalgebra. -/
@[simp, grind =]
theorem extendVeronesePoissonDerivation_apply
    (f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) :
    extendVeronesePoissonDerivation hd D hD f.1 = (D f).1 :=
  (existsUnique_modGraded_poissonDerivation_extension hd D hD).choose_spec.1.2.2 f

/-- `extendVeronesePoissonDerivation hd D hD` is a Poisson derivation of `FreePoissonAlgebra K σ`.
-/
theorem extendVeronesePoissonDerivation_isPoissonDerivation :
    (extendVeronesePoissonDerivation hd D hD).IsPoissonDerivation (bracket K σ) :=
  (existsUnique_modGraded_poissonDerivation_extension hd D hD).choose_spec.1.1

/-- `extendVeronesePoissonDerivation hd D hD` is a `d`-graded derivation. -/
theorem extendVeronesePoissonDerivation_isModGraded :
    IsModGraded d (extendVeronesePoissonDerivation hd D hD) :=
  (existsUnique_modGraded_poissonDerivation_extension hd D hD).choose_spec.1.2.1

/-- Uniqueness of `extendVeronesePoissonDerivation`: any `K`-derivation of
`FreePoissonAlgebra K σ` agreeing with `D` on the `d`-th Veronese subalgebra equals
`extendVeronesePoissonDerivation hd D hD`. -/
theorem extendVeronesePoissonDerivation_unique
    {S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ)}
    (hExt : ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
      S f.1 = (D f).1) :
    S = extendVeronesePoissonDerivation hd D hD :=
  derivation_eq_of_eq_on_veronese hd D hExt (extendVeronesePoissonDerivation_apply hd D hD)

end ExtendVeroneseAPI

/-- Concrete `n`-variable specialization of Lemma 2 (`main.tex:332`) for
`P⟨x_1, ..., x_n⟩` (`σ = Fin n`) with `2 ≤ n` and `2 ≤ d`. -/
theorem existsUnique_modGraded_poissonDerivation_extension_fin
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K (Fin n) d)) :
    ∃! S : Derivation K (FreePoissonAlgebra K (Fin n)) (FreePoissonAlgebra K (Fin n)),
      S.IsPoissonDerivation (bracket K (Fin n)) ∧ IsModGraded d S ∧
        ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d,
          S f.1 = (D f).1 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact existsUnique_modGraded_poissonDerivation_extension (by omega : 1 ≤ d) D hD

section UniqueCounterexample

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def uniqueFreePoissonEquivPolynomial (K σ : Type*) [Field K] [Unique σ] :
    FreePoissonAlgebra K σ ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift
      ((LinearMap.toSpanSingleton K (Polynomial K) Polynomial.X).comp
        (FreeLieAlgebra.uniqueLieEquiv K (α := σ)).toLinearMap))
    (Polynomial.aeval (of K (default : σ)))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id, id_eq,
        of_def, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_comp]
      change (LinearMap.toSpanSingleton K (Polynomial K) Polynomial.X)
        (FreeLieAlgebra.uniqueLieEquiv K (FreeLieAlgebra.of K (default : σ))) = Polynomial.X
      rw [FreeLieAlgebra.uniqueLieEquiv_of, LinearMap.toSpanSingleton_apply, one_smul])
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x ↦ by
      have hx : x = FreeLieAlgebra.uniqueLieEquiv K x • FreeLieAlgebra.of K (default : σ) := by
        simpa only [FreeLieAlgebra.uniqueLieEquiv_symm_apply] using
          ((FreeLieAlgebra.uniqueLieEquiv K (α := σ)).symm_apply_apply x).symm
      rw [hx]
      change Polynomial.aeval (of K (default : σ)) (SymmetricAlgebra.lift _
          (SymmetricAlgebra.ι K _ (FreeLieAlgebra.uniqueLieEquiv K x •
            FreeLieAlgebra.of K (default : σ)))) =
        SymmetricAlgebra.ι K _ (FreeLieAlgebra.uniqueLieEquiv K x •
          FreeLieAlgebra.of K (default : σ))
      rw [map_smul, map_smul, map_smul, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
      change FreeLieAlgebra.uniqueLieEquiv K x • Polynomial.aeval (of K (default : σ))
          ((LinearMap.toSpanSingleton K (Polynomial K) Polynomial.X)
            (FreeLieAlgebra.uniqueLieEquiv K (FreeLieAlgebra.of K (default : σ)))) = _
      rw [FreeLieAlgebra.uniqueLieEquiv_of, LinearMap.toSpanSingleton_apply, one_smul,
        Polynomial.aeval_X, ← of_def])

private lemma uniqueFreePoissonEquivPolynomial_symm_X (K σ : Type*) [Field K] [Unique σ] :
    (uniqueFreePoissonEquivPolynomial K σ).symm Polynomial.X = of K (default : σ) := by
  change Polynomial.aeval (of K (default : σ)) Polynomial.X = of K (default : σ)
  rw [Polynomial.aeval_X]

private lemma uniqueFreePoissonEquivPolynomial_of (K σ : Type*) [Field K] [Unique σ] :
    uniqueFreePoissonEquivPolynomial K σ (of K (default : σ)) = Polynomial.X := by
  rw [← uniqueFreePoissonEquivPolynomial_symm_X K σ, AlgEquiv.apply_symm_apply]

/-- **Sharpness counterexample at `n = 1`**: over any field `K` (including characteristic zero), if
`[Unique σ]` and `2 ≤ d`, then `FreePoissonAlgebra K σ` has zero Poisson bracket and there exists
a locally nilpotent Poisson derivation `D` of its `d`-th Veronese subalgebra (`X^d ↦ 1`) that
cannot be extended to any `K`-derivation of `FreePoissonAlgebra K σ`. -/
theorem exists_veronese_poissonDerivation_not_extendable_of_unique
    {K σ : Type*} [Field K] [Unique σ] {d : ℕ} (hd : 2 ≤ d) :
    ∃ D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d),
      D.IsPoissonDerivation (veroneseBracket K σ d) ∧ D.IsLocallyNilpotent ∧
        ∀ S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ),
          ¬ ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
            S f.1 = (D f).1 := by
  let φ := uniqueFreePoissonEquivPolynomial K σ
  have hφ_of : φ (of K (default : σ)) = Polynomial.X :=
    uniqueFreePoissonEquivPolynomial_of K σ
  have hφ_symm_X : φ.symm Polynomial.X = of K (default : σ) :=
    uniqueFreePoissonEquivPolynomial_symm_X K σ
  have hbracket_zero : bracket K σ = 0 := by
    refine (isPoissonBracket_bracket K σ).eq_of_eq_on_generators
      LinearMap.isPoissonBracket_zero (SymmetricAlgebra.adjoin_range_ι K _) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [SymmetricAlgebra.liePoissonBracket_ι_ι,
      (FreeLieAlgebra.isLieAbelian_of_subsingleton K (α := σ)).trivial x y, map_zero]
    rfl
  have hver_bracket_zero : veroneseBracket K σ d = 0 := by
    ext f g; simp [coe_veroneseBracket_apply, hbracket_zero]
  let V := GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d
  let xd : FreePoissonAlgebra K σ := (of K (default : σ)) ^ d
  have hxd_mem : xd ∈ V := by
    have hgr : xd ∈ homogeneousSubmodule K σ (d * 1) := by
      simpa only [xd, smul_eq_mul] using
        SetLike.pow_mem_graded d (of_mem_homogeneousSubmodule_one (R := K) (default : σ))
    exact GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d 1) hgr
  let toV : Polynomial K →ₐ[K] V := Polynomial.aeval (⟨xd, hxd_mem⟩ : V)
  have htoV_val : ∀ p : Polynomial K, (toV p : FreePoissonAlgebra K σ) =
      φ.symm (Polynomial.expand K d p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | monomial n c =>
      conv_rhs =>
        rw [Polynomial.expand_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
          ← Polynomial.algebraMap_eq, AlgEquiv.commutes, map_pow, hφ_symm_X, mul_comm n d, pow_mul]
      simp only [toV, Polynomial.aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow,
        Subalgebra.coe_algebraMap, xd]
  have htoV_inj : Function.Injective toV := fun p q hpq ↦ by
    have h1 := congrArg (fun z : V ↦ φ z.1) hpq
    rw [htoV_val, htoV_val, φ.apply_symm_apply, φ.apply_symm_apply] at h1
    exact Polynomial.expand_injective (by omega : 0 < d) h1
  have htoV_surj : Function.Surjective toV := fun f ↦ by
    let p : Polynomial K := φ f.1
    have hp_coeff : ∀ n : ℕ, ¬ d ∣ n → p.coeff n = 0 := fun n hdn ↦ by
      have hdecomp : (DirectSum.decompose (homogeneousSubmodule K σ) f.1 n :
          FreePoissonAlgebra K σ) = 0 :=
        (GradedAlgebra.mem_veroneseSubalgebra_iff (homogeneousSubmodule K σ)).mp f.2 n hdn
      have hp_eq : f.1 = ∑ k ∈ p.support, p.coeff k • (of K (default : σ)) ^ k := by
        apply φ.injective; rw [map_sum]
        conv_lhs => change p; rw [p.as_sum_support_C_mul_X_pow]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, map_pow, hφ_of, Algebra.smul_def, Polynomial.algebraMap_eq]
      let decompL := (DirectSum.decomposeLinearEquiv (homogeneousSubmodule K σ)).toLinearMap
      have hsum_decomp : (DirectSum.decompose (homogeneousSubmodule K σ) f.1 n :
          FreePoissonAlgebra K σ) =
          ∑ k ∈ p.support, if k = n then p.coeff n • (of K (default : σ)) ^ n else 0 := by
        have hsum1 : decompL f.1 = ∑ k ∈ p.support,
            decompL (p.coeff k • (of K (default : σ)) ^ k) := by
          conv_lhs => rw [hp_eq]
          exact map_sum decompL _ p.support
        have hsum2 : (DirectSum.decompose (homogeneousSubmodule K σ) f.1 n :
            FreePoissonAlgebra K σ) = ∑ k ∈ p.support, (DirectSum.decompose
              (homogeneousSubmodule K σ) (p.coeff k • (of K (default : σ)) ^ k) n :
              FreePoissonAlgebra K σ) := by
          change (decompL f.1 n : FreePoissonAlgebra K σ) = _
          rw [hsum1, DirectSum.sum_apply, Submodule.coe_sum]; rfl
        rw [hsum2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_mem : p.coeff k • (of K (default : σ)) ^ k ∈ homogeneousSubmodule K σ k :=
          Submodule.smul_mem _ _ <| by
            simpa only [smul_eq_mul, mul_one] using
              SetLike.pow_mem_graded k (of_mem_homogeneousSubmodule_one (R := K) (default : σ))
        split_ifs with hkn
        · subst hkn; exact DirectSum.decompose_of_mem_same (homogeneousSubmodule K σ) hk_mem
        · exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule K σ) hk_mem hkn
      rw [hdecomp] at hsum_decomp
      by_cases hn_supp : n ∈ p.support
      · rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [hk])
            (fun h ↦ absurd hn_supp h)] at hsum_decomp
        simp only [↓reduceIte] at hsum_decomp
        have hX := congrArg φ hsum_decomp.symm
        rw [map_zero, map_smul, map_pow, hφ_of, Algebra.smul_def, Polynomial.algebraMap_eq] at hX
        have hC := (mul_eq_zero.mp hX).resolve_right (pow_ne_zero n Polynomial.X_ne_zero)
        exact absurd (Polynomial.C_eq_zero.mp hC) (Polynomial.mem_support_iff.mp hn_supp)
      · exact Polynomial.notMem_support_iff.mp hn_supp
    let q : Polynomial K := ∑ n ∈ p.support, Polynomial.monomial (n / d) (p.coeff n)
    refine ⟨q, Subtype.ext ?_⟩
    rw [htoV_val]; apply φ.injective; rw [φ.apply_symm_apply]
    change Polynomial.expand K d q = p
    rw [map_sum]
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Polynomial.expand_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Nat.div_mul_cancel (by_contra fun hnd ↦ Polynomial.mem_support_iff.mp hn (hp_coeff n hnd))]
  let eV : Polynomial K ≃ₐ[K] V := AlgEquiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
  let D : Derivation K V V := derivationEquivCongr eV Polynomial.derivative'
  refine ⟨D, ?_, ?_, fun S hExt ↦ ?_⟩
  · rw [hver_bracket_zero, Derivation.isPoissonDerivation_iff]; intro f g; simp
  · rw [isLocallyNilpotent_derivationEquivCongr_iff]
    intro p
    refine ⟨p.natDegree + 1, ?_⟩
    have hiter : ∀ (m : ℕ) (r : Polynomial K),
        (⇑(Polynomial.derivative' : Derivation K (Polynomial K) (Polynomial K)))^[m] r =
          Polynomial.derivative^[m] r := fun m r ↦ by
      induction m generalizing r with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
    rw [hiter, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)]
  · have hD_xd : D ⟨xd, hxd_mem⟩ = 1 := by
      have heV_X : eV Polynomial.X = ⟨xd, hxd_mem⟩ := Subtype.ext <| by
        change (toV Polynomial.X : FreePoissonAlgebra K σ) = xd; simp [toV]
      rw [← heV_X, derivationEquivCongr_apply, eV.symm_apply_apply]
      simp [Polynomial.derivative'_apply]
    have hS_xd : S xd = 1 := by
      simpa only [hD_xd, OneMemClass.coe_one] using hExt ⟨xd, hxd_mem⟩
    let S_poly : Derivation K (Polynomial K) (Polynomial K) := derivationEquivCongr φ S
    have hS_poly_pow : S_poly (Polynomial.X ^ d) = 1 := by
      rw [derivationEquivCongr_apply, map_pow, hφ_symm_X,
        show of K (default : σ) ^ d = xd from rfl, hS_xd, map_one]
    rw [S_poly.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hS_poly_pow
    have h0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) hS_poly_pow
    have hc0 : ((d : Polynomial K) * Polynomial.X ^ (d - 1) * S_poly Polynomial.X).coeff 0 = 0 := by
      have hpow : (Polynomial.X : Polynomial K) ^ (d - 1) =
          Polynomial.X * Polynomial.X ^ (d - 2) := by
        rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
      rw [hpow, show (d : Polynomial K) * (Polynomial.X * Polynomial.X ^ (d - 2)) *
          S_poly Polynomial.X = Polynomial.X *
          ((d : Polynomial K) * Polynomial.X ^ (d - 2) * S_poly Polynomial.X) by ring,
        Polynomial.coeff_X_mul_zero]
    rw [← mul_assoc] at h0; rw [hc0, AddMonoidAlgebra.coeff_one_zero] at h0; exact zero_ne_one h0

end UniqueCounterexample

end Lemma2

/-! ### 6. Locally nilpotent derivation ascent from `P_0` to `P` -/

section Lemma3

/-- **Locally nilpotent derivation ascent for free Poisson algebras**: over a characteristic-zero
field `K` (`1 ≤ d`), if a `K`-derivation `S` of `FreePoissonAlgebra K σ` preserves the `d`-th
Veronese subalgebra and its restriction to the Veronese subalgebra is locally nilpotent, then `S`
is locally nilpotent on `FreePoissonAlgebra K σ`. -/
theorem poisson_isLocallyNilpotent_of_veronese
    {K σ : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ)}
    (hS : ∀ f ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
      S f ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
    (hLND : (derivationRestrictSubalgebra S
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) hS).IsLocallyNilpotent) :
    S.IsLocallyNilpotent := by
  let w := FreeLieAlgebra.homogeneousBasisWeight K σ
  let e := equivMvPolynomial K σ
  let eV := veroneseEquivMvPolynomial K σ d
  let S_mv := derivationEquivCongr e S
  have hS_mv : ∀ p ∈ weightedVeroneseSubalgebra K w d,
      S_mv p ∈ weightedVeroneseSubalgebra K w d := fun p hp ↦ by
    have hmem : e.symm p ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := by
      rw [← equivMvPolynomial_mem_veroneseSubalgebra_iff K σ d (e.symm p)]
      dsimp only [e, w]
      simpa only [AlgEquiv.apply_symm_apply] using hp
    exact (equivMvPolynomial_mem_veroneseSubalgebra_iff K σ d _).mpr (hS _ hmem)
  have hres_eq : derivationRestrictSubalgebra S_mv
      (weightedVeroneseSubalgebra K w d) hS_mv =
      derivationEquivCongr eV
        (derivationRestrictSubalgebra S
          (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) hS) := by
    refine Derivation.ext fun p ↦ Subtype.ext ?_
    dsimp only [S_mv, eV, e]
    rw [coe_derivationRestrictSubalgebra_apply, derivationEquivCongr_apply,
      derivationEquivCongr_apply, coe_veroneseEquivMvPolynomial_apply,
      coe_derivationRestrictSubalgebra_apply, coe_veroneseEquivMvPolynomial_symm_apply]
  have hLND_mv : (derivationRestrictSubalgebra S_mv
      (weightedVeroneseSubalgebra K w d) hS_mv).IsLocallyNilpotent := by
    rw [hres_eq, isLocallyNilpotent_derivationEquivCongr_iff]
    exact hLND
  exact (isLocallyNilpotent_derivationEquivCongr_iff e S).mp
    (isLocallyNilpotent_of_weightedVeronese hd hS_mv hLND_mv)

/-- Over a characteristic-zero field `K` (`1 ≤ d`), if a `K`-derivation `S` of
`FreePoissonAlgebra K σ` extends a locally nilpotent derivation `D` of its `d`-th Veronese
subalgebra, then `S` is locally nilpotent on `FreePoissonAlgebra K σ`. -/
theorem poisson_isLocallyNilpotent_of_extends_veronese
    {K σ : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)}
    (hLND : D.IsLocallyNilpotent)
    {S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ)}
    (hExt : ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
      S f.1 = (D f).1) :
    S.IsLocallyNilpotent := by
  have hS : ∀ f ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
      S f ∈ GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d := fun f hf ↦ by
    rw [hExt ⟨f, hf⟩]
    exact (D ⟨f, hf⟩).2
  have hres : derivationRestrictSubalgebra S
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d) hS = D :=
    Derivation.ext fun f ↦ Subtype.ext (hExt f)
  exact poisson_isLocallyNilpotent_of_veronese hd hS (hres ▸ hLND)

/-- **Lemma 3**: over a characteristic-zero field `K`, if `[Nontrivial σ]` and
`1 ≤ d`, every locally nilpotent Poisson derivation `D` of the `d`-th Veronese subalgebra
`GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d` extends uniquely to a locally
nilpotent `d`-graded Poisson derivation of `FreePoissonAlgebra K σ`. -/
theorem existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension
    {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K σ d))
    (hLND : D.IsLocallyNilpotent) :
    ∃! S : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ),
      S.IsPoissonDerivation (bracket K σ) ∧ IsModGraded d S ∧ S.IsLocallyNilpotent ∧
        ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d,
          S f.1 = (D f).1 := by
  obtain ⟨S, ⟨hSP, hSgr, hExt⟩, huniq⟩ :=
    existsUnique_modGraded_poissonDerivation_extension hd D hD
  refine ⟨S, ⟨hSP, hSgr, poisson_isLocallyNilpotent_of_extends_veronese hd hLND hExt, hExt⟩, ?_⟩
  rintro S' ⟨hS'P, hS'gr, _, hS'Ext⟩
  exact huniq S' ⟨hS'P, hS'gr, hS'Ext⟩

/-- The canonical extension `extendVeronesePoissonDerivation hd D hD` is locally nilpotent whenever
`D` is locally nilpotent. -/
theorem extendVeronesePoissonDerivation_isLocallyNilpotent
    {K σ : Type*} [Field K] [CharZero K] [Nontrivial σ] {d : ℕ} (hd : 1 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K σ) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K σ d))
    (hLND : D.IsLocallyNilpotent) :
    (extendVeronesePoissonDerivation hd D hD).IsLocallyNilpotent :=
  poisson_isLocallyNilpotent_of_extends_veronese hd hLND
    (extendVeronesePoissonDerivation_apply hd D hD)

/-- Concrete `n`-variable specialization of Lemma 3 (`main.tex:413`) for
`P⟨x_1, ..., x_n⟩` (`σ = Fin n`) with `2 ≤ n` and `2 ≤ d`. -/
theorem existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension_fin
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d)
    (D : Derivation K
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d)
      (GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d))
    (hD : D.IsPoissonDerivation (veroneseBracket K (Fin n) d))
    (hLND : D.IsLocallyNilpotent) :
    ∃! S : Derivation K (FreePoissonAlgebra K (Fin n)) (FreePoissonAlgebra K (Fin n)),
      S.IsPoissonDerivation (bracket K (Fin n)) ∧ IsModGraded d S ∧ S.IsLocallyNilpotent ∧
        ∀ f : GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule K (Fin n)) d,
          S f.1 = (D f).1 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension
    (by omega : 1 ≤ d) D hD hLND

end Lemma3

/-! ### 4. Non-vacuity witness on `FreePoissonAlgebra ℚ (Fin 2)` -/

section ShearWitness

/-- First-order tangent Lie algebra `L ⊕ L` used to construct Lie derivations by universal
property. -/
@[ext]
structure TangentLie (L : Type*) where
  /-- Underlying element in `L`. -/
  val : L
  /-- Derivation component in `L`. -/
  der : L

instance instAddCommGroupTangentLie {L : Type*} [AddCommGroup L] : AddCommGroup (TangentLie L) where
  add x y := ⟨x.val + y.val, x.der + y.der⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.val, -x.der⟩
  sub x y := ⟨x.val - y.val, x.der - y.der⟩
  nsmul n x := ⟨n • x.val, n • x.der⟩; zsmul n x := ⟨n • x.val, n • x.der⟩
  add_assoc _ _ _ := TangentLie.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TangentLie.ext (zero_add _) (zero_add _)
  add_zero _ := TangentLie.ext (add_zero _) (add_zero _)
  add_comm _ _ := TangentLie.ext (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := TangentLie.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := TangentLie.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TangentLie.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := TangentLie.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := TangentLie.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TangentLie.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TangentLie.ext (neg_add_cancel _) (neg_add_cancel _)

instance instModuleTangentLie {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] :
    Module R (TangentLie L) where
  smul r x := ⟨r • x.val, r • x.der⟩
  one_smul _ := TangentLie.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := TangentLie.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := TangentLie.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := TangentLie.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := TangentLie.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := TangentLie.ext (zero_smul R _) (zero_smul R _)

instance instLieRingTangentLie {L : Type*} [LieRing L] : LieRing (TangentLie L) where
  bracket x y := ⟨⁅x.val, y.val⁆, ⁅x.val, y.der⁆ + ⁅x.der, y.val⁆⟩
  add_lie x y z := by
    ext <;> [exact add_lie x.val y.val z.val;
      (change ⁅x.val + y.val, z.der⁆ + ⁅x.der + y.der, z.val⁆ =
          (⁅x.val, z.der⁆ + ⁅x.der, z.val⁆) + (⁅y.val, z.der⁆ + ⁅y.der, z.val⁆)
       rw [add_lie, add_lie]; abel)]
  lie_add x y z := by
    ext <;> [exact lie_add x.val y.val z.val;
      (change ⁅x.val, y.der + z.der⁆ + ⁅x.der, y.val + z.val⁆ =
          (⁅x.val, y.der⁆ + ⁅x.der, y.val⁆) + (⁅x.val, z.der⁆ + ⁅x.der, z.val⁆)
       rw [lie_add, lie_add]; abel)]
  lie_self x := by
    ext <;> [exact lie_self x.val;
      (change ⁅x.val, x.der⁆ + ⁅x.der, x.val⁆ = 0; rw [← lie_skew x.val x.der, neg_add_cancel])]
  leibniz_lie x y z := by
    ext <;> [exact leibniz_lie x.val y.val z.val;
      (change ⁅x.val, ⁅y.val, z.der⁆ + ⁅y.der, z.val⁆⁆ + ⁅x.der, ⁅y.val, z.val⁆⁆ =
          (⁅⁅x.val, y.val⁆, z.der⁆ + ⁅⁅x.val, y.der⁆ + ⁅x.der, y.val⁆, z.val⁆) +
            (⁅y.val, ⁅x.val, z.der⁆ + ⁅x.der, z.val⁆⁆ + ⁅y.der, ⁅x.val, z.val⁆⁆)
       simp only [lie_add, add_lie]
       rw [leibniz_lie x.val y.val z.der, leibniz_lie x.val y.der z.val,
         leibniz_lie x.der y.val z.val]; abel)]

instance instLieAlgebraTangentLie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieAlgebra R (TangentLie L) where
  lie_smul r x y := by
    ext <;> [exact lie_smul r x.val y.val;
      (change ⁅x.val, r • y.der⁆ + ⁅x.der, r • y.val⁆ = r • (⁅x.val, y.der⁆ + ⁅x.der, y.val⁆)
       rw [lie_smul, lie_smul, smul_add])]

/-- Lie algebra homomorphism from `FreeLieAlgebra ℚ (Fin 2)` into `TangentLie` sending `0 ↦ 1`,
`1 ↦ 0`. -/
noncomputable def shearLieHom :
    FreeLieAlgebra ℚ (Fin 2) →ₗ⁅ℚ⁆ TangentLie (FreeLieAlgebra ℚ (Fin 2)) :=
  FreeLieAlgebra.lift ℚ fun
    | 0 => ⟨FreeLieAlgebra.of ℚ 0, FreeLieAlgebra.of ℚ 1⟩
    | 1 => ⟨FreeLieAlgebra.of ℚ 1, 0⟩

private lemma shearLieHom_val (x : FreeLieAlgebra ℚ (Fin 2)) :
    (shearLieHom x).val = x := by
  let fst : TangentLie (FreeLieAlgebra ℚ (Fin 2)) →ₗ⁅ℚ⁆ FreeLieAlgebra ℚ (Fin 2) :=
    { toFun := TangentLie.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      map_lie' := rfl }
  have hcomp : fst.comp shearLieHom = LieHom.id := by
    apply FreeLieAlgebra.hom_ext; intro i; fin_cases i <;> simp [fst, shearLieHom]
  exact DFunLike.congr_fun hcomp x

/-- The `ℚ`-linear shear Lie derivation on `FreeLieAlgebra ℚ (Fin 2)` sending `0 ↦ 1` and
`1 ↦ 0`. -/
noncomputable def shearLieEnd : Module.End ℚ (FreeLieAlgebra ℚ (Fin 2)) where
  toFun x := (shearLieHom x).der
  map_add' x y := by simp only [map_add]; rfl
  map_smul' r x := by simp only [map_smul]; rfl

private lemma shearLieEnd_of_zero :
    shearLieEnd (FreeLieAlgebra.of ℚ (0 : Fin 2)) = FreeLieAlgebra.of ℚ 1 := by
  change (shearLieHom (FreeLieAlgebra.of ℚ 0)).der = _; simp [shearLieHom]

private lemma shearLieEnd_of_one :
    shearLieEnd (FreeLieAlgebra.of ℚ (1 : Fin 2)) = 0 := by
  change (shearLieHom (FreeLieAlgebra.of ℚ 1)).der = 0; simp [shearLieHom]

private lemma shearLieEnd_lie (x y : FreeLieAlgebra ℚ (Fin 2)) :
    shearLieEnd ⁅x, y⁆ = ⁅x, shearLieEnd y⁆ + ⁅shearLieEnd x, y⁆ := by
  change (shearLieHom ⁅x, y⁆).der = _; rw [LieHom.map_lie]
  change ⁅(shearLieHom x).val, (shearLieHom y).der⁆ +
      ⁅(shearLieHom x).der, (shearLieHom y).val⁆ = _
  rw [shearLieHom_val, shearLieHom_val]; rfl

private lemma shearLieEnd_pow_lie_eq_zero {n m : ℕ} {x y : FreeLieAlgebra ℚ (Fin 2)}
    (hx : (shearLieEnd ^ n) x = 0) (hy : (shearLieEnd ^ m) y = 0) :
    (shearLieEnd ^ (n + m)) ⁅x, y⁆ = 0 := by
  induction n generalizing x y m with
  | zero => simp only [Module.End.one_eq_id, pow_zero, LinearMap.id_apply] at hx; simp [hx]
  | succ n ih =>
    induction m generalizing y with
    | zero => simp only [Module.End.one_eq_id, pow_zero, LinearMap.id_apply] at hy; simp [hy]
    | succ m ihm =>
      have hx' : (shearLieEnd ^ n) (shearLieEnd x) = 0 := by
        simpa only [pow_succ, mul_apply_eq_comp] using hx
      have hy' : (shearLieEnd ^ m) (shearLieEnd y) = 0 := by
        simpa only [pow_succ, mul_apply_eq_comp] using hy
      rw [Nat.succ_add, pow_succ, mul_apply_eq_comp, shearLieEnd_lie, map_add, add_comm,
        ih hx' hy, zero_add, Nat.add_succ, ← Nat.succ_add, ihm hy']

private lemma shearLieEnd_nilpotent_word (w : FreeMagma (Fin 2)) :
    ∃ n : ℕ, (shearLieEnd ^ n) (TauCeti.FreeLieAlgebra.word ℚ w) = 0 := by
  induction w with
  | ih1 i =>
    fin_cases i
    · exact ⟨2, by simp [pow_two, TauCeti.FreeLieAlgebra.word_of,
        shearLieEnd_of_zero, shearLieEnd_of_one]⟩
    · exact ⟨1, by simp [TauCeti.FreeLieAlgebra.word_of, shearLieEnd_of_one]⟩
  | ih2 u v ihu ihv =>
    obtain ⟨n, hn⟩ := ihu; obtain ⟨m, hm⟩ := ihv
    exact ⟨n + m, by rw [TauCeti.FreeLieAlgebra.word_mul]; exact shearLieEnd_pow_lie_eq_zero hn hm⟩

/-- Explicit nonzero locally nilpotent `d`-graded Poisson derivation of
`FreePoissonAlgebra ℚ (Fin 2)` sending `of ℚ 0 ↦ of ℚ 1` and `of ℚ 1 ↦ 0`. -/
noncomputable def shearDerivationRatFinTwo :
    Derivation ℚ (FreePoissonAlgebra ℚ (Fin 2)) (FreePoissonAlgebra ℚ (Fin 2)) :=
  SymmetricAlgebra.derivationOfEnd ℚ (FreeLieAlgebra ℚ (Fin 2)) shearLieEnd

/-- `shearDerivationRatFinTwo` maps `of ℚ 0` to `of ℚ 1`. -/
@[simp]
theorem shearDerivationRatFinTwo_of_zero :
    shearDerivationRatFinTwo (of ℚ (0 : Fin 2)) = of ℚ 1 := by
  rw [shearDerivationRatFinTwo, of_def, of_def, SymmetricAlgebra.derivationOfEnd_ι,
    shearLieEnd_of_zero]

/-- `shearDerivationRatFinTwo` maps `of ℚ 1` to `0`. -/
@[simp]
theorem shearDerivationRatFinTwo_of_one :
    shearDerivationRatFinTwo (of ℚ (1 : Fin 2)) = 0 := by
  rw [shearDerivationRatFinTwo, of_def, SymmetricAlgebra.derivationOfEnd_ι,
    shearLieEnd_of_one, map_zero]

/-- `shearDerivationRatFinTwo` is a Poisson derivation of `FreePoissonAlgebra ℚ (Fin 2)`. -/
theorem shearDerivationRatFinTwo_isPoissonDerivation :
    shearDerivationRatFinTwo.IsPoissonDerivation (bracket ℚ (Fin 2)) := by
  refine isPoissonDerivation_of_eq_on_generators (isPoissonBracket_bracket ℚ (Fin 2))
    shearDerivationRatFinTwo (SymmetricAlgebra.adjoin_range_ι ℚ _) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [SymmetricAlgebra.liePoissonBracket_ι_ι, shearDerivationRatFinTwo,
    SymmetricAlgebra.derivationOfEnd_ι, SymmetricAlgebra.derivationOfEnd_ι,
    SymmetricAlgebra.derivationOfEnd_ι, shearLieEnd_lie, map_add,
    SymmetricAlgebra.liePoissonBracket_ι_ι, SymmetricAlgebra.liePoissonBracket_ι_ι, add_comm]

/-- `shearDerivationRatFinTwo` is `d`-graded for every `d : ℕ`. -/
theorem shearDerivationRatFinTwo_isModGraded (d : ℕ) :
    IsModGraded d shearDerivationRatFinTwo := by
  intro i; fin_cases i
  · dsimp; rw [shearDerivationRatFinTwo_of_zero]; exact of_mem_modSubmodule_one (1 : Fin 2)
  · dsimp; rw [shearDerivationRatFinTwo_of_one]; exact zero_mem _

/-- `shearDerivationRatFinTwo` is locally nilpotent on `FreePoissonAlgebra ℚ (Fin 2)`. -/
theorem shearDerivationRatFinTwo_isLocallyNilpotent :
    shearDerivationRatFinTwo.IsLocallyNilpotent := by
  have htop : (shearDerivationRatFinTwo.locallyNilpotentSubalgebra :
      Subalgebra ℚ (FreePoissonAlgebra ℚ (Fin 2))) = ⊤ := by
    rw [eq_top_iff, ← SymmetricAlgebra.adjoin_range_ι_comp_eq_top_of_span_eq_top
        (TauCeti.FreeLieAlgebra.word ℚ : FreeMagma (Fin 2) → _)
        (TauCeti.FreeLieAlgebra.span_range_word ℚ (Fin 2)),
      Algebra.adjoin_le_iff]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn⟩ := shearLieEnd_nilpotent_word w
    exact (Derivation.mem_locallyNilpotentSubalgebra_iff _ _).mpr ⟨n, by
      change (⇑shearDerivationRatFinTwo)^[n]
        (SymmetricAlgebra.ι ℚ (FreeLieAlgebra ℚ (Fin 2)) (TauCeti.FreeLieAlgebra.word ℚ w)) = 0
      rw [shearDerivationRatFinTwo, SymmetricAlgebra.iterate_derivationOfEnd_ι, hn, map_zero]⟩
  exact fun a ↦ (Derivation.mem_locallyNilpotentSubalgebra_iff _ a).mp (htop ▸ Algebra.mem_top)

/-- Intended-domain non-vacuity witness: the restriction of `shearDerivationRatFinTwo` to the
`2`-nd Veronese subalgebra of `FreePoissonAlgebra ℚ (Fin 2)` is a nonzero locally nilpotent
Poisson derivation satisfying all hypotheses of Lemmas 2 and 3, and `shearDerivationRatFinTwo` is
its unique extension. -/
theorem shearDerivationRatFinTwo_veronese_two_witness :
    let V := GradedAlgebra.veroneseSubalgebra (homogeneousSubmodule ℚ (Fin 2)) 2
    let hV : ∀ f ∈ V, shearDerivationRatFinTwo f ∈ V := fun _ hf ↦
      (shearDerivationRatFinTwo_isModGraded 2).apply_mem_veroneseSubalgebra
        shearDerivationRatFinTwo_isPoissonDerivation hf
    let D₀ := derivationRestrictSubalgebra shearDerivationRatFinTwo V hV
    D₀.IsPoissonDerivation (veroneseBracket ℚ (Fin 2) 2) ∧
      D₀.IsLocallyNilpotent ∧
      (D₀ ⟨of ℚ (0 : Fin 2) ^ 2, of_zero_sq_mem_veroneseSubalgebra_two_rat⟩ ≠ 0) := by
  intro V hV D₀
  refine ⟨(shearDerivationRatFinTwo_isModGraded 2).isPoissonDerivation_restrictSubalgebra
      shearDerivationRatFinTwo_isPoissonDerivation, ?_, ?_⟩
  · intro f
    obtain ⟨n, hn⟩ := shearDerivationRatFinTwo_isLocallyNilpotent f.1
    refine ⟨n, Subtype.ext ?_⟩
    rw [coe_iterate_derivationRestrictSubalgebra, hn, ZeroMemClass.coe_zero]
  · intro h0
    have hval := congrArg (fun z : V ↦
      MvPolynomial.aeval (fun _ ↦ (1 : ℚ)) (equivMvPolynomial ℚ (Fin 2) z.1)) h0
    have hsq : shearDerivationRatFinTwo (of ℚ (0 : Fin 2) ^ 2) =
        (2 : ℚ) • (of ℚ (0 : Fin 2) * of ℚ (1 : Fin 2)) := by
      rw [sq, shearDerivationRatFinTwo.leibniz, shearDerivationRatFinTwo_of_zero, smul_eq_mul,
        ← one_smul ℚ (of ℚ 0 * of ℚ 1), ← add_smul]
      norm_num
    simp only [D₀, coe_derivationRestrictSubalgebra_apply, hsq, ZeroMemClass.coe_zero,
      map_zero, map_smul, map_mul, equivMvPolynomial_of, MvPolynomial.aeval_X, mul_one,
      smul_eq_mul] at hval
    norm_num at hval

end ShearWitness

end FreePoissonAlgebra

end Papers.arxiv_2307_07823
