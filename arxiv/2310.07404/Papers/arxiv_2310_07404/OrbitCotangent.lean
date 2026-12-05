module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.FakhruddinLocalAlgebra
public import Papers.arxiv_2310_07404.LocalGlobalPeriod

import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Orbit Coordinate Algebra over $\mathbb{Z}_2$ and Cotangent Space Intertwining

Constructs the coordinate $\mathbb{Z}_2$-subalgebra $A \subseteq \mathrm{Fin}(2^j) \to
\mathbb{Z}_2$ of the reduced closed subscheme supported on a $2^j$-periodic $\mathbb{Z}_2$-orbit
at the origin, and proves that the cyclic permutation $\sigma$ induces a cotangent map on
$\mathfrak{m}/\mathfrak{m}^2$ intertwined with the block upper-triangular operator
$(c, w) \mapsto (c + \langle u, w\rangle, \tilde{D} w)$ on $\mathbb{F}_2 \times \mathbb{F}_2^N$.

## Main declarations

* `Papers.arxiv_2310_07404.orbitEvalAlgHom`, `Papers.arxiv_2310_07404.orbitSubalgebra`: the
  evaluation $\mathbb{Z}_2$-algebra homomorphism and coordinate subalgebra of a finite family of
  points in $\mathbb{A}^N(\mathbb{Z}_2)$.
* `Papers.arxiv_2310_07404.isLocalRing_orbitSubalgebra`,
  `Papers.arxiv_2310_07404.finrank_orbitSubalgebra`,
  `Papers.arxiv_2310_07404.orbitSubalgebra_mem_cyclicPerm`: locality, $\mathbb{Z}_2$-rank, and
  cyclic-shift invariance of `orbitSubalgebra`.
* `Papers.arxiv_2310_07404.cotangentLiftMap`,
  `Papers.arxiv_2310_07404.cotangentLiftMap_three_mul_g_eq`,
  `Papers.arxiv_2310_07404.cotangentLiftMap_pow_eq_one_of_geom_zero`: the $\mathbb{F}_2$-linear
  lift on $\mathbb{F}_2 \times \mathbb{F}_2^N$ and its order bounds.
* `Papers.arxiv_2310_07404.orbit_cotangent_intertwine`: surjective intertwining from
  `cotangentLiftMap u Dtilde` to `localCotangentMap (restrictCyclicPerm A hpres)`.

## Source correspondence

* Section 3 (`A Tighter Upper Bound`, , lines 296–320 of
  `main.tex`, `arXiv:2310.07404v1`).

## Formalization Notes

In Section 3 (, lines 308–314), the proof states that $f_*$ on
$\mathfrak{n}/\mathfrak{n}^2$ is represented by $\mathrm{diag}(1, \tilde{D})$ over $\mathbb{F}_2$
and that the order $h$ of $f_{Z,*}$ divides $g(\tilde{D})$. When $\mathrm{ord}_2(f(0)) = 1$,
the constant term contributes a nonzero off-diagonal row in `cotangentLiftMap`, so $h$ divides
$2 g(\tilde{D})$ rather than $g(\tilde{D})$.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix BigOperators

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

/-! ### 1. Reduced Closed Subscheme Coordinate Algebra over $\mathbb{Z}_2$ -/

section OrbitSubalgebra

/-- Evaluation `ℤ_[2]`-algebra homomorphism `MvPolynomial (Fin N) ℤ_[2] →ₐ[ℤ_[2]] (Fin M → ℤ_[2])`
along a finite family of points `pts : Fin M → (Fin N → ℤ_[2])`. -/
noncomputable def orbitEvalAlgHom {N M : ℕ} (pts : Fin M → (Fin N → ℤ_[2])) :
    MvPolynomial (Fin N) ℤ_[2] →ₐ[ℤ_[2]] (Fin M → ℤ_[2]) where
  toFun Q i := MvPolynomial.eval (pts i) Q
  map_one' := by ext i; simp
  map_mul' P Q := by ext i; simp
  map_zero' := by ext i; simp
  map_add' P Q := by ext i; simp
  commutes' r := by ext i; simp

@[simp] lemma orbitEvalAlgHom_apply {N M : ℕ} (pts : Fin M → (Fin N → ℤ_[2]))
    (Q : MvPolynomial (Fin N) ℤ_[2]) (i : Fin M) :
    orbitEvalAlgHom pts Q i = MvPolynomial.eval (pts i) Q := rfl

/-- The coordinate `ℤ_[2]`-subalgebra `A = im(orbitEvalAlgHom pts) ⊆ (Fin M → ℤ_[2])` of the
reduced closed subscheme supported on `pts`. -/
noncomputable def orbitSubalgebra {N M : ℕ} (pts : Fin M → (Fin N → ℤ_[2])) :
    Subalgebra ℤ_[2] (Fin M → ℤ_[2]) :=
  AlgHom.range (orbitEvalAlgHom pts)

private lemma padicTwo_dvd_eval_sub_zero {N : ℕ} (Q : MvPolynomial (Fin N) ℤ_[2])
    {x : Fin N → ℤ_[2]} (hx : ∀ c : Fin N, (2 : ℤ_[2]) ∣ x c) :
    (2 : ℤ_[2]) ∣ Q.eval x - Q.eval 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p c _ =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, sub_zero]
    exact dvd_mul_of_dvd_right (hx c) _

/-- When every point in `pts` has coordinates divisible by `2` in `ℤ_[2]` (`M ≠ 0`),
`orbitSubalgebra pts` is a local ring. -/
lemma isLocalRing_orbitSubalgebra {N M : ℕ} [NeZero M] (pts : Fin M → (Fin N → ℤ_[2]))
    (hdiv : ∀ (i : Fin M) (c : Fin N), (2 : ℤ_[2]) ∣ pts i c) :
    IsLocalRing (orbitSubalgebra pts) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isLocalRing_of_forall_dvd_sub (p := 2) (orbitSubalgebra pts) fun a ha i j ↦ ?_
  rcases ha with ⟨Q, rfl⟩
  have hi : (2 : ℤ_[2]) ∣ Q.eval (pts i) - Q.eval 0 := padicTwo_dvd_eval_sub_zero Q (hdiv i)
  have hj : (2 : ℤ_[2]) ∣ Q.eval (pts j) - Q.eval 0 := padicTwo_dvd_eval_sub_zero Q (hdiv j)
  have hsub : Q.eval (pts i) - Q.eval (pts j) =
      (Q.eval (pts i) - Q.eval 0) - (Q.eval (pts j) - Q.eval 0) := by ring
  change (2 : ℤ_[2]) ∣ Q.eval (pts i) - Q.eval (pts j)
  rw [hsub]
  exact dvd_sub hi hj

/-- When `pts` is injective, `orbitSubalgebra pts` has `ℤ_[2]`-rank `M`. -/
lemma finrank_orbitSubalgebra {N M : ℕ} (pts : Fin M → (Fin N → ℤ_[2]))
    (hinj : Function.Injective pts) :
    Module.finrank ℤ_[2] (orbitSubalgebra pts) = M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · calc Module.finrank ℤ_[2] (orbitSubalgebra pts)
        ≤ Module.finrank ℤ_[2] (Fin M → ℤ_[2]) :=
          Submodule.finrank_le (Subalgebra.toSubmodule (orbitSubalgebra pts))
      _ = M := Module.finrank_fin_fun ℤ_[2]
  · classical
    have hdiff : ∀ (i k : Fin M), i ≠ k → ∃ c : Fin N, pts i c ≠ pts k c := by
      intro i k hik
      by_contra hall
      push Not at hall
      exact hik (hinj (funext hall))
    choose c hc using hdiff
    let L : Fin M → MvPolynomial (Fin N) ℤ_[2] := fun i ↦
      ∏ k ∈ Finset.univ.attach,
        if hik : i = k.1 then 1
        else MvPolynomial.X (c i k.1 hik) - MvPolynomial.C (pts k.1 (c i k.1 hik))
    let d : Fin M → ℤ_[2] := fun i ↦ (L i).eval (pts i)
    have hd_ne : ∀ i : Fin M, d i ≠ 0 := by
      intro i
      dsimp only [d, L]
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro k _
      split_ifs with hik
      · simp
      · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
        exact hc i k.1 hik
    have hL_eval : ∀ i j : Fin M, (L i).eval (pts j) = if j = i then d i else 0 := by
      intro i j
      by_cases hji : j = i
      · subst hji; simp [d]
      · simp only [hji, ↓reduceIte]
        dsimp only [L]
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, Finset.mem_univ j⟩) ?_
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
    let bvec : Fin M → orbitSubalgebra pts := fun i ↦
      ⟨orbitEvalAlgHom pts (L i), ⟨L i, rfl⟩⟩
    have hli : LinearIndependent ℤ_[2] bvec := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum i
      have hval := congrFun (congrArg (Subalgebra.val (orbitSubalgebra pts)) hsum) i
      rw [map_sum, Finset.sum_apply] at hval
      have hterm : ∀ x : Fin M,
          ((Subalgebra.val (orbitSubalgebra pts)) (coeff x • bvec x)) i =
            if x = i then coeff i * d i else 0 := by
        intro x
        change coeff x * (L x).eval (pts i) = if x = i then coeff i * d i else 0
        by_cases hxi : x = i
        · subst hxi; simp [hL_eval]
        · have hix : i ≠ x := Ne.symm hxi
          simp [hL_eval, hix, hxi]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      exact (mul_eq_zero.mp hval).resolve_right (hd_ne i)
    have : Module.Finite ℤ_[2] ↥(orbitSubalgebra pts) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (orbitSubalgebra pts).toSubmodule)
    calc M = Fintype.card (Fin M) := (Fintype.card_fin M).symm
      _ ≤ Module.finrank ℤ_[2] (orbitSubalgebra pts) := hli.fintype_card_le_finrank

/-- When `pts (i + 1) = fun c ↦ MvPolynomial.eval (pts i) (F c)`, `orbitSubalgebra pts` is
preserved by `cyclicPermAlgEquiv ℤ_[2] M`. -/
lemma orbitSubalgebra_mem_cyclicPerm {N M : ℕ} [NeZero M] (pts : Fin M → (Fin N → ℤ_[2]))
    (F : Fin N → MvPolynomial (Fin N) ℤ_[2])
    (hstep : ∀ i : Fin M, pts (i + 1) = fun c ↦ MvPolynomial.eval (pts i) (F c)) :
    ∀ a ∈ orbitSubalgebra pts, cyclicPermAlgEquiv ℤ_[2] M a ∈ orbitSubalgebra pts := by
  rintro _ ⟨Q, rfl⟩
  refine ⟨MvPolynomial.bind₁ F Q, funext fun i ↦ ?_⟩
  change MvPolynomial.eval (pts i) (MvPolynomial.bind₁ F Q) = MvPolynomial.eval (pts (i + 1)) Q
  rw [hstep i]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, hp]

end OrbitSubalgebra

/-! ### 2. Cotangent Space Intertwining and Order Bound -/

section CotangentOrder

/-- Block upper-triangular `𝔽_2`-linear operator `(c, w) ↦ (c + ∑ r, u r * w r, D̃ *ᵥ w)` on
`ZMod 2 × (Fin N → ZMod 2)` representing `f_*` on `𝔫 / 𝔫^2`. -/
def cotangentLiftMap {N : ℕ} (u : Fin N → ZMod 2) (D : Matrix (Fin N) (Fin N) (ZMod 2)) :
    (ZMod 2 × (Fin N → ZMod 2)) →ₗ[ZMod 2] (ZMod 2 × (Fin N → ZMod 2)) where
  toFun z := (z.1 + ∑ r : Fin N, u r * z.2 r, D *ᵥ z.2)
  map_add' z₁ z₂ := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · simp only [Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' a z := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    · simp only [Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Application formula for `cotangentLiftMap`. -/
@[simp] lemma cotangentLiftMap_apply {N : ℕ} (u : Fin N → ZMod 2)
    (D : Matrix (Fin N) (Fin N) (ZMod 2)) (z : ZMod 2 × (Fin N → ZMod 2)) :
    cotangentLiftMap u D z = (z.1 + ∑ r : Fin N, u r * z.2 r, D *ᵥ z.2) := rfl

lemma cotangentLiftMap_pow_apply {N : ℕ} (u : Fin N → ZMod 2)
    (D : Matrix (Fin N) (Fin N) (ZMod 2)) (t : ℕ) (z : ZMod 2 × (Fin N → ZMod 2)) :
    (cotangentLiftMap u D ^ t) z =
      (z.1 + ∑ s ∈ Finset.range t, ∑ r : Fin N, u r * ((D ^ s) *ᵥ z.2) r, (D ^ t) *ᵥ z.2) := by
  induction t generalizing z with
  | zero => simp
  | succ t iht =>
    rw [pow_succ', mul_apply_eq_comp, iht, cotangentLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
    ext
    · simp only [Finset.sum_range_succ]
      ring
    · simp only [Matrix.mulVec_mulVec, ← pow_succ']

/-- If `D ^ g` is idempotent over `ZMod 2`, then `(cotangentLiftMap u D) ^ (3 * g) =
(cotangentLiftMap u D) ^ g`. -/
lemma cotangentLiftMap_three_mul_g_eq {N : ℕ} (u : Fin N → ZMod 2)
    (D : Matrix (Fin N) (Fin N) (ZMod 2)) {g : ℕ} (hidemp : IsIdempotentElem (D ^ g)) :
    cotangentLiftMap u D ^ (3 * g) = cotangentLiftMap u D ^ g := by
  refine LinearMap.ext fun z ↦ ?_
  have hD2 : D ^ (2 * g) = D ^ g := by
    rw [two_mul, pow_add]; exact hidemp.eq
  have hD3 : D ^ (3 * g) = D ^ g := by
    calc D ^ (3 * g) = D ^ (g + 2 * g) := by congr 1; omega
      _ = D ^ g * D ^ (2 * g) := pow_add D g (2 * g)
      _ = D ^ g * D ^ g := by rw [hD2]
      _ = D ^ g := hidemp.eq
  rw [cotangentLiftMap_pow_apply, cotangentLiftMap_pow_apply, hD3]
  congr 1
  have hsplit : Finset.range (3 * g) =
      Finset.range g ∪ ((Finset.range g).image (· + g) ∪ (Finset.range g).image (· + 2 * g)) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hs
      by_cases h1 : s < g
      · exact Or.inl h1
      · by_cases h2 : s < 2 * g
        · exact Or.inr (Or.inl ⟨s - g, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨s - 2 * g, by omega, by omega⟩)
    · rintro (h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> omega
  have hdisj1 : Disjoint (Finset.range g)
      ((Finset.range g).image (· + g) ∪ (Finset.range g).image (· + 2 * g)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image] at hs1 hs2
    rcases hs2 with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega
  have hdisj2 : Disjoint ((Finset.range g).image (· + g)) ((Finset.range g).image (· + 2 * g)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range, Finset.mem_image] at hs1 hs2
    rcases hs1 with ⟨x, _, rfl⟩
    rcases hs2 with ⟨y, _, hy⟩
    omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hcopy :
      (∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + g)) *ᵥ z.2) r) +
        (∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + 2 * g)) *ᵥ z.2) r) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have heq_pow : D ^ (x + 2 * g) = D ^ (x + g) := by
      rw [pow_add, pow_add, hD2]
    rw [heq_pow, ← mul_two]
    exact mul_eq_zero_of_right _ (by decide)
  calc z.1 + (∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ x) *ᵥ z.2) r +
        ((∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + g)) *ᵥ z.2) r) +
          (∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + 2 * g)) *ᵥ z.2) r)))
      = z.1 + ((∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ x) *ᵥ z.2) r) +
          ((∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + g)) *ᵥ z.2) r) +
            (∑ x ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ (x + 2 * g)) *ᵥ z.2) r))) := rfl
    _ = z.1 + ∑ s ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ s) *ᵥ z.2) r := by
          rw [hcopy, add_zero]

/-- If `D ^ g = 1` and `∑_{s < g} D ^ s = 0` over `ZMod 2`,
then `(cotangentLiftMap u D) ^ g = 1`. -/
lemma cotangentLiftMap_pow_eq_one_of_geom_zero {N : ℕ} (u : Fin N → ZMod 2)
    (D : Matrix (Fin N) (Fin N) (ZMod 2)) {g : ℕ} (hDg : D ^ g = 1)
    (hgeom : ∑ s ∈ Finset.range g, D ^ s = 0) :
    cotangentLiftMap u D ^ g = 1 := by
  refine LinearMap.ext fun z ↦ Prod.ext ?_ ?_
  · rw [cotangentLiftMap_pow_apply]
    change z.1 + ∑ s ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ s) *ᵥ z.2) r = z.1
    have hzero : (∑ s ∈ Finset.range g, ∑ r : Fin N, u r * ((D ^ s) *ᵥ z.2) r) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.mul_sum]
      have hsum_r : (∑ s ∈ Finset.range g, ((D ^ s) *ᵥ z.2) r) =
          ((∑ s ∈ Finset.range g, D ^ s) *ᵥ z.2) r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum_r, hgeom, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
    rw [hzero, add_zero]
  · rw [cotangentLiftMap_pow_apply]
    change (D ^ g) *ᵥ z.2 = z.2
    rw [hDg, Matrix.one_mulVec]

private lemma exists_zmod2_dvd_sub (x : ℤ_[2]) :
    ∃ c : ZMod 2, (2 : ℤ_[2]) ∣ x - (c.val : ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : PadicInt.zmodRepr x < 2 := PadicInt.zmodRepr_lt_p x
  refine ⟨⟨PadicInt.zmodRepr x, hlt⟩, ?_⟩
  have hmem : x - (PadicInt.zmodRepr x : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact PadicInt.sub_zmodRepr_mem x
  rw [Ideal.mem_span_singleton] at hmem
  change (2 : ℤ_[2]) ∣ x - (PadicInt.zmodRepr x : ℤ_[2])
  simpa using hmem

private lemma fin_val_add_one_of_lt {m : ℕ} [NeZero m] (i : Fin m) (hlt : i.1 + 1 < m) :
    (i + 1).1 = i.1 + 1 := by
  have h1 : (1 : Fin m).1 = 1 % m := Fin.val_one' m
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlt]

private lemma fin_val_add_one_of_eq {m : ℕ} [NeZero m] (i : Fin m) (heq : i.1 + 1 = m) :
    (i + 1).1 = 0 := by
  have h1 : (1 : Fin m).1 = 1 % m := Fin.val_one' m
  by_cases hm1 : m = 1
  · subst hm1; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) (i + 1) 0)
  · rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : 1 < m), heq, Nat.mod_self]

private lemma orbit_pts_step {N j : ℕ} [NeZero (2 ^ j)]
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j)
    (i : Fin (2 ^ j)) :
    affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[(i + 1).1]
      (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))))) =
      fun c ↦ MvPolynomial.eval
        (affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
          (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))))))
        (affEndoEquiv N ℤ_[2] (padicIntEndo 2 N g) c) := by
  set g₂ := padicIntEndo 2 N g
  set P₂ := padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))
  let stepPt : ℕ → (Fin N → ℤ_[2]) :=
    fun k ↦ affPointEquiv N ℤ_[2] ((endoPointOverStep g₂)^[k] P₂)
  change stepPt (i + 1).1 = fun c ↦ MvPolynomial.eval (stepPt i.1) (affEndoEquiv N ℤ_[2] g₂ c)
  by_cases hilt : i.1 + 1 < 2 ^ j
  · rw [fin_val_add_one_of_lt i hilt]
    dsimp only [stepPt]
    rw [Function.iterate_succ_apply', affPointEquiv_endoPointOverStep]
  · have hilt_eq : i.1 + 1 = 2 ^ j := by omega
    have hper2 : (endoPointOverStep g₂)^[2 ^ j] P₂ = P₂ := by
      have hp2_eq : primitivePeriod (endoPointOverStep g₂) P₂ = 2 ^ j := by
        rw [primitivePeriod_padicInt_eq]; exact hper
      rw [← hp2_eq]; exact iterate_primitivePeriod _ _
    have h0eq : stepPt 0 = stepPt (2 ^ j) := by
      dsimp only [stepPt]
      rw [Function.iterate_zero_apply]
      conv_lhs => rw [← hper2]
    rw [fin_val_add_one_of_eq i hilt_eq, h0eq]
    dsimp only [stepPt]
    have hstep2j : (endoPointOverStep g₂)^[2 ^ j] P₂ = (endoPointOverStep g₂)^[i.1 + 1] P₂ :=
      congrArg (fun k ↦ (endoPointOverStep g₂)^[k] P₂) hilt_eq.symm
    rw [hstep2j, Function.iterate_succ_apply', affPointEquiv_endoPointOverStep]

private lemma orbit_pts_dvd_two {N j : ℕ}
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hmod : ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c)
    (i : Fin (2 ^ j)) (c : Fin N) :
    (2 : ℤ_[2]) ∣ affPointEquiv N ℤ_[2]
      ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
        (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))))) c := by
  let g₂ := padicIntEndo 2 N g
  let P₂ := padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))
  have h1 := iterate_endoPointOverStep_coe g₂ P₂ i.1
  have h2 := congrArg Subtype.val (padicIntEndo_iterateEndo (p := 2) g i.1)
  have h3 := congrArg Subtype.val (padicIntPoint_comp (p := 2)
    (zeroSection (Fin N) (Spec (.of ℤ))) (iterateEndo g i.1))
  dsimp only [g₂, P₂] at h1 h2 h3
  have hpt_eq : (endoPointOverStep g₂)^[i.1] P₂ =
      padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g i.1) :=
    Subtype.ext (by rw [h1, ← h2, ← h3])
  change (2 : ℤ_[2]) ∣ affPointEquiv N ℤ_[2] ((endoPointOverStep g₂)^[i.1] P₂) c
  rw [hpt_eq, affPointEquiv_padicIntPoint]
  have hmod1 : ∀ c', (2 : ℤ) ^ 1 ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c' :=
    fun c' ↦ by rw [pow_one]; exact hmod c'
  obtain ⟨q, hq⟩ := dvd_intPointEquiv_zeroSection_iterateEndo g hmod1 i.1 c
  rw [pow_one] at hq
  refine ⟨(q : ℤ_[2]), ?_⟩
  dsimp only
  rw [hq]; push_cast; ring

private lemma mvPolynomial_eval₂_C_zero {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) :
    MvPolynomial.eval₂ (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) 0 Q =
      MvPolynomial.C (Q.eval 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp]

private lemma mvPolynomial_sub_linear_mem_span_sq {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) :
    Q - (MvPolynomial.C (Q.eval 0) +
      ∑ r : Fin N, MvPolynomial.C ((MvPolynomial.pderiv r Q).eval 0) * MvPolynomial.X r) ∈
      (Ideal.span (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R))) ^ 2 := by
  have ht := mvPolynomial_eval_sub_linear_mem_span_sq
    (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) Q)
    (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)
  have hevX : (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) Q).eval
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) = Q := by
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_eta Q
  have hev0 : (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) Q).eval 0 =
      MvPolynomial.C (Q.eval 0) := by
    rw [MvPolynomial.eval_map]
    exact mvPolynomial_eval₂_C_zero Q
  have hpderiv : ∀ r : Fin N,
      (MvPolynomial.pderiv r
        (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) Q)).eval 0 =
        MvPolynomial.C ((MvPolynomial.pderiv r Q).eval 0) := by
    intro r
    rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    exact mvPolynomial_eval₂_C_zero (MvPolynomial.pderiv r Q)
  rw [hevX, hev0] at ht
  simp_rw [hpderiv] at ht
  exact ht

/-- For an endomorphism `g` fixing `0` modulo `2` whose orbit at `0` has primitive period `2 ^ j`,
the induced cyclic permutation on `CotangentSpace A` of the `2`-adic orbit algebra `A` is
intertwined with `cotangentLiftMap u Dtilde` via a surjection `π`. -/
lemma orbit_cotangent_intertwine {N j : ℕ} [NeZero (2 ^ j)]
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j)
    (hmod : ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c) :
    let pts : Fin (2 ^ j) → (Fin N → ℤ_[2]) :=
      fun i ↦ affPointEquiv N ℤ_[2]
        ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
          (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))))
    let A := orbitSubalgebra pts
    ∃ (hloc : IsLocalRing A) (hpres : ∀ x ∈ A, cyclicPermAlgEquiv ℤ_[2] (2 ^ j) x ∈ A)
      (π : (ZMod 2 × (Fin N → ZMod 2)) → @IsLocalRing.CotangentSpace A _ hloc),
      Function.Surjective π ∧
        ∀ z, @localCotangentMap A A _ hloc _ hloc
            (restrictCyclicPerm A hpres : A →+* A) inferInstance (π z) =
          π (cotangentLiftMap
            (fun c ↦
              ((intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c / 2 : ℤ) : ZMod 2))
            ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2)))ᵀ z) := by
  intro pts A
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hloc : IsLocalRing A := isLocalRing_orbitSubalgebra pts (orbit_pts_dvd_two g hmod)
  have hpres : ∀ x ∈ A, cyclicPermAlgEquiv ℤ_[2] (2 ^ j) x ∈ A :=
    orbitSubalgebra_mem_cyclicPerm pts (affEndoEquiv N ℤ_[2] (padicIntEndo 2 N g))
      (orbit_pts_step g hper)
  have hpts0 : pts 0 = 0 := by
    dsimp only [pts]
    simp [padicIntPoint_zeroSection, affPointEquiv_zeroSection]
  have hdiv_pts : ∀ (i : Fin (2 ^ j)) (c : Fin N), (2 : ℤ_[2]) ∣ pts i c :=
    orbit_pts_dvd_two g hmod
  let F₂ : Fin N → MvPolynomial (Fin N) ℤ_[2] :=
    fun r ↦ MvPolynomial.map (Int.castRingHom ℤ_[2]) (intEndoEquiv N g r)
  have hstep : ∀ i : Fin (2 ^ j), pts (i + 1) = fun c ↦ MvPolynomial.eval (pts i) (F₂ c) := by
    intro i
    dsimp only [pts]
    rw [orbit_pts_step g hper i]
    ext c
    rw [congrFun (affEndoEquiv_padicIntEndo g) c]
  clear_value pts
  let u : Fin N → ZMod 2 :=
    fun c ↦ ((intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c / 2 : ℤ) : ZMod 2)
  let Dtilde : Matrix (Fin N) (Fin N) (ZMod 2) :=
    (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
  refine ⟨hloc, hpres, ?_⟩
  have hmem_m : ∀ (Q : MvPolynomial (Fin N) ℤ_[2]), (2 : ℤ_[2]) ∣ Q.eval 0 →
      (⟨orbitEvalAlgHom pts Q, ⟨Q, rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    intro Q hQ0
    rw [mem_maximalIdeal_of_forall_dvd_sub (p := 2) A]
    intro i
    have hsub := padicTwo_dvd_eval_sub_zero Q (hdiv_pts i)
    simpa [sub_add_cancel] using dvd_add hsub hQ0
  have hmem_m2_of_span_sq : ∀ (Q : MvPolynomial (Fin N) ℤ_[2]),
      Q ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ_[2]))) ^ 2 →
      (⟨orbitEvalAlgHom pts Q, ⟨Q, rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A ^ 2 := by
    intro Q hQ
    rw [pow_two] at hQ ⊢
    have hzero_of_span : ∀ P ∈ (Ideal.span (Set.range
        (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ_[2]))),
        P.eval 0 = 0 := by
      intro P hP
      rw [Ideal.mem_span_range_iff_exists_fun] at hP
      obtain ⟨c, rfl⟩ := hP
      simp
    refine Submodule.mul_induction_on hQ (fun P₁ hP₁ P₂' hP₂ ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hm1 : (⟨orbitEvalAlgHom pts P₁, ⟨P₁, rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
        hmem_m P₁ (by rw [hzero_of_span P₁ hP₁]; exact dvd_zero _)
      have hm2 : (⟨orbitEvalAlgHom pts P₂', ⟨P₂', rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
        hmem_m P₂' (by rw [hzero_of_span P₂' hP₂]; exact dvd_zero _)
      have hmul : (⟨orbitEvalAlgHom pts (P₁ * P₂'), ⟨P₁ * P₂', rfl⟩⟩ : A) =
          ⟨orbitEvalAlgHom pts P₁, ⟨P₁, rfl⟩⟩ * ⟨orbitEvalAlgHom pts P₂', ⟨P₂', rfl⟩⟩ :=
        Subtype.ext (map_mul (orbitEvalAlgHom pts) P₁ P₂')
      rw [hmul]
      exact Ideal.mul_mem_mul hm1 hm2
    · have hadd : (⟨orbitEvalAlgHom pts (a + b), ⟨a + b, rfl⟩⟩ : A) =
          ⟨orbitEvalAlgHom pts a, ⟨a, rfl⟩⟩ + ⟨orbitEvalAlgHom pts b, ⟨b, rfl⟩⟩ :=
        Subtype.ext (map_add (orbitEvalAlgHom pts) a b)
      rw [hadd]
      exact Ideal.add_mem _ ha hb
  have hmem_m2_two_X : ∀ (c : Fin N),
      (⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X c),
        ⟨MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X c, rfl⟩⟩ : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
    intro c
    have h2 : (⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2])),
        ⟨MvPolynomial.C (2 : ℤ_[2]), rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
      hmem_m _ (by simp)
    have hX : (⟨orbitEvalAlgHom pts (MvPolynomial.X c),
        ⟨MvPolynomial.X c, rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
      hmem_m _ (by simp)
    have hmul : (⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X c),
        ⟨MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X c, rfl⟩⟩ : A) =
        ⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2])), ⟨MvPolynomial.C (2 : ℤ_[2]), rfl⟩⟩ *
          ⟨orbitEvalAlgHom pts (MvPolynomial.X c), ⟨MvPolynomial.X c, rfl⟩⟩ :=
      Subtype.ext (map_mul (orbitEvalAlgHom pts) _ _)
    rw [pow_two, hmul]
    exact Ideal.mul_mem_mul h2 hX
  have hmem_m2_four :
      (⟨orbitEvalAlgHom pts (MvPolynomial.C (4 : ℤ_[2])),
        ⟨MvPolynomial.C (4 : ℤ_[2]), rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A ^ 2 := by
    have h2 : (⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2])),
        ⟨MvPolynomial.C (2 : ℤ_[2]), rfl⟩⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
      hmem_m _ (by simp)
    have hmul : (⟨orbitEvalAlgHom pts (MvPolynomial.C (4 : ℤ_[2])),
        ⟨MvPolynomial.C (4 : ℤ_[2]), rfl⟩⟩ : A) =
        ⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2])), ⟨MvPolynomial.C (2 : ℤ_[2]), rfl⟩⟩ *
          ⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2])),
            ⟨MvPolynomial.C (2 : ℤ_[2]), rfl⟩⟩ := by
      refine Subtype.ext ?_
      change orbitEvalAlgHom pts (MvPolynomial.C 4) =
        orbitEvalAlgHom pts (MvPolynomial.C 2) * orbitEvalAlgHom pts (MvPolynomial.C 2)
      rw [← map_mul, ← map_mul]
      norm_num
    rw [pow_two, hmul]
    exact Ideal.mul_mem_mul h2 h2
  let liftPoly : ZMod 2 × (Fin N → ZMod 2) → MvPolynomial (Fin N) ℤ_[2] := fun z ↦
    MvPolynomial.C ((2 : ℤ_[2]) * (z.1.val : ℤ_[2])) +
      ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * MvPolynomial.X r
  have hlift_mem : ∀ z, (⟨orbitEvalAlgHom pts (liftPoly z), ⟨liftPoly z, rfl⟩⟩ : A) ∈
      IsLocalRing.maximalIdeal A := by
    intro z
    refine hmem_m (liftPoly z) ?_
    simp [liftPoly]
  let π : (ZMod 2 × (Fin N → ZMod 2)) → IsLocalRing.CotangentSpace A := fun z ↦
    IsLocalRing.toCotangentSpace A
      ⟨⟨orbitEvalAlgHom pts (liftPoly z), ⟨liftPoly z, rfl⟩⟩, hlift_mem z⟩
  refine ⟨π, ?_, ?_⟩
  · intro v
    obtain ⟨⟨a, ha_mem⟩, rfl⟩ := (IsLocalRing.maximalIdeal A).toCotangent_surjective v
    let Q := Classical.choose a.2
    have hQ_eq : a = ⟨orbitEvalAlgHom pts Q, ⟨Q, rfl⟩⟩ :=
      Subtype.ext (Classical.choose_spec a.2).symm
    have hQ0_dvd : (2 : ℤ_[2]) ∣ Q.eval 0 := by
      have ha0 := maximalIdeal_subalgebra_le_dvd_p (p := 2) A ha_mem (0 : Fin (2 ^ j))
      rw [hQ_eq] at ha0
      simpa [hpts0] using ha0
    obtain ⟨q₀, hq₀⟩ := hQ0_dvd
    obtain ⟨c₀, hc₀⟩ := exists_zmod2_dvd_sub q₀
    have hw_ex : ∀ r : Fin N, ∃ w : ZMod 2,
        (2 : ℤ_[2]) ∣ (MvPolynomial.pderiv r Q).eval 0 - (w.val : ℤ_[2]) :=
      fun r ↦ exists_zmod2_dvd_sub ((MvPolynomial.pderiv r Q).eval 0)
    choose w₀ hw₀ using hw_ex
    refine ⟨(c₀, w₀), ?_⟩
    dsimp only [π]
    rw [IsLocalRing.toCotangentSpace_apply, Ideal.toCotangent_eq]
    obtain ⟨b₀, hb₀⟩ := hc₀
    choose b₁ hb₁ using hw₀
    let R_rem := Q - (MvPolynomial.C (MvPolynomial.eval 0 Q) +
      ∑ r : Fin N, MvPolynomial.C ((MvPolynomial.pderiv r Q).eval 0) * MvPolynomial.X r)
    have hR_rem : R_rem ∈
        (Ideal.span (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ_[2]))) ^ 2 :=
      mvPolynomial_sub_linear_mem_span_sq Q
    have hdiff_poly : liftPoly (c₀, w₀) - Q =
        -(MvPolynomial.C (4 : ℤ_[2]) * MvPolynomial.C b₀) -
          (∑ r : Fin N, (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X r) * MvPolynomial.C (b₁ r)) -
          R_rem := by
      dsimp only [liftPoly, R_rem]
      have hq₀' : MvPolynomial.eval 0 Q = 2 * (c₀.val : ℤ_[2]) + 4 * b₀ := by
        rw [hq₀, eq_add_of_sub_eq hb₀]; ring
      have hw₀' : ∀ r : Fin N, (MvPolynomial.pderiv r Q).eval 0 =
          ((w₀ r).val : ℤ_[2]) + 2 * b₁ r := fun r ↦ by
        rw [eq_add_of_sub_eq (hb₁ r)]; ring
      rw [hq₀']
      simp_rw [hw₀']
      simp only [map_add, map_mul, map_ofNat, add_mul, Finset.sum_add_distrib]
      have hcomm : (∑ x : Fin N, 2 * MvPolynomial.X x * MvPolynomial.C (b₁ x)) =
          ∑ x : Fin N, 2 * MvPolynomial.C (b₁ x) * MvPolynomial.X x :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hcomm]
      ring
    have hsub_A : (⟨orbitEvalAlgHom pts (liftPoly (c₀, w₀)), ⟨liftPoly (c₀, w₀), rfl⟩⟩ : A) - a =
        ⟨orbitEvalAlgHom pts (liftPoly (c₀, w₀) - Q), ⟨_, rfl⟩⟩ := by
      rw [hQ_eq]; exact Subtype.ext (by simp)
    rw [Submodule.coe_mk, Submodule.coe_mk, hsub_A, hdiff_poly]
    have heq_A :
        (⟨orbitEvalAlgHom pts (-(MvPolynomial.C (4 : ℤ_[2]) * MvPolynomial.C b₀) -
          (∑ r : Fin N, (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X r) * MvPolynomial.C (b₁ r)) -
          R_rem), ⟨_, rfl⟩⟩ : A) =
        -(⟨orbitEvalAlgHom pts (MvPolynomial.C (4 : ℤ_[2])), ⟨_, rfl⟩⟩ *
            ⟨orbitEvalAlgHom pts (MvPolynomial.C b₀), ⟨_, rfl⟩⟩) -
          (∑ r : Fin N,
            ⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X r), ⟨_, rfl⟩⟩ *
              ⟨orbitEvalAlgHom pts (MvPolynomial.C (b₁ r)), ⟨_, rfl⟩⟩) -
          ⟨orbitEvalAlgHom pts R_rem, ⟨_, rfl⟩⟩ := by
      refine Subtype.ext ?_
      simp [map_sub, map_neg, map_mul, map_sum]
    rw [heq_A]
    refine Ideal.sub_mem _
      (Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_right _ _ hmem_m2_four))
        (Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ (hmem_m2_two_X r)))
      (hmem_m2_of_span_sq R_rem hR_rem)
  · intro z
    dsimp only [π]
    rw [localCotangentMap_toCotangentSpace, IsLocalRing.toCotangentSpace_apply,
      IsLocalRing.toCotangentSpace_apply, Ideal.toCotangent_eq]
    have hdiff_mem :
        (⟨orbitEvalAlgHom pts
          (MvPolynomial.bind₁ F₂ (liftPoly z) -
            liftPoly (cotangentLiftMap u Dtildeᵀ z)), ⟨_, rfl⟩⟩ : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      have hF_expand : ∀ r : Fin N, ∃ (qr : ℤ_[2]) (drs : Fin N → ℤ_[2])
          (Rr : MvPolynomial (Fin N) ℤ_[2]),
          Rr ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ_[2]))) ^ 2 ∧
          F₂ r =
            MvPolynomial.C (2 * ((u r).val : ℤ_[2]) + 4 * qr) +
            (∑ s : Fin N, MvPolynomial.C (((Dtilde r s).val : ℤ_[2]) + 2 * drs s) *
              MvPolynomial.X s) + Rr := by
        intro r
        have hconst0 : (intEndoEquiv N g r).eval 0 =
            intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) r := by
          rw [intPointEquiv_comp, intPointEquiv_zeroSection]
        obtain ⟨k₀, hk₀⟩ := hmod r
        have hdiv_eq : intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) r / 2 = k₀ := by
          rw [hk₀, Int.mul_ediv_cancel_left _ (by decide)]
        have hk₀_mod : k₀ = ((u r).val : ℤ) + 2 * (k₀ / 2) := by
          dsimp only [u]
          rw [hdiv_eq]
          have hval : ((k₀ : ZMod 2).val : ℤ) = k₀ % 2 := ZMod.val_intCast k₀
          have hediv := Int.mul_ediv_add_emod k₀ 2
          omega
        have heval₂0 : ∀ P : MvPolynomial (Fin N) ℤ,
            MvPolynomial.eval₂ (Int.castRingHom ℤ_[2]) 0 P =
              Int.castRingHom ℤ_[2] (P.eval 0) := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp [hp]
          | mul_X p c hp => simp
        refine ⟨((k₀ / 2 : ℤ) : ℤ_[2]),
          fun s ↦ (((intEndoJacobianAtZero g r s) / 2 : ℤ) : ℤ_[2]),
          F₂ r - (MvPolynomial.C (MvPolynomial.eval 0 (F₂ r)) +
            ∑ s : Fin N, MvPolynomial.C ((MvPolynomial.pderiv s (F₂ r)).eval 0) *
              MvPolynomial.X s),
          mvPolynomial_sub_linear_mem_span_sq (F₂ r), ?_⟩
        have hev0 : (F₂ r).eval 0 =
            2 * ((u r).val : ℤ_[2]) + 4 * ((k₀ / 2 : ℤ) : ℤ_[2]) := by
          dsimp only [F₂]
          rw [MvPolynomial.eval_map, heval₂0, hconst0, hk₀]
          have h2k₀ : (2 * k₀ : ℤ) = 2 * ((u r).val : ℤ) + 4 * (k₀ / 2) := by omega
          rw [h2k₀, map_add, map_mul, map_mul, map_ofNat, map_ofNat]
          change 2 * (((u r).val : ℤ) : ℤ_[2]) + 4 * ((k₀ / 2 : ℤ) : ℤ_[2]) = _
          rw [Int.cast_natCast]
        have hpderiv0 : ∀ s : Fin N,
            (MvPolynomial.pderiv s (F₂ r)).eval 0 =
              ((Dtilde r s).val : ℤ_[2]) +
                2 * (((intEndoJacobianAtZero g r s) / 2 : ℤ) : ℤ_[2]) := by
          intro s
          dsimp only [F₂]
          rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, heval₂0]
          change Int.castRingHom ℤ_[2] (intEndoJacobianAtZero g r s) = _
          have hval : ((Dtilde r s).val : ℤ) = (intEndoJacobianAtZero g r s) % 2 :=
            ZMod.val_intCast (intEndoJacobianAtZero g r s)
          have hediv := Int.mul_ediv_add_emod (intEndoJacobianAtZero g r s) 2
          have hint : intEndoJacobianAtZero g r s =
              ((Dtilde r s).val : ℤ) + 2 * ((intEndoJacobianAtZero g r s) / 2) := by omega
          conv_lhs => rw [hint]
          rw [map_add, map_mul, map_ofNat]
          change (((Dtilde r s).val : ℤ) : ℤ_[2]) +
            2 * (((intEndoJacobianAtZero g r s) / 2 : ℤ) : ℤ_[2]) = _
          rw [Int.cast_natCast]
        simp_rw [hev0, hpderiv0]
        simp only [map_add, map_mul, map_ofNat, add_mul, Finset.sum_add_distrib]
        ring
      choose qr drs Rr hRr_mem hFr_eq using hF_expand
      have hbind_lift : MvPolynomial.bind₁ F₂ (liftPoly z) =
          MvPolynomial.C (2 * (z.1.val : ℤ_[2])) +
            ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * F₂ r := by
        simp [liftPoly, map_add, map_sum, map_mul]
      rw [hbind_lift]
      dsimp only [liftPoly, cotangentLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hmod_c : ∃ q_c : ℤ_[2],
          ((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ_[2]) =
            (z.1.val : ℤ_[2]) + (∑ r : Fin N, ((u r).val : ℤ_[2]) * ((z.2 r).val : ℤ_[2])) +
              2 * q_c := by
        have hres : (((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ_[2]) -
            ((z.1.val : ℤ_[2]) + ∑ r : Fin N, ((u r).val : ℤ_[2]) * ((z.2 r).val : ℤ_[2]))) =
            (((((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ) -
              ((z.1.val : ℤ) +
                ∑ r : Fin N, ((u r).val : ℤ) * ((z.2 r).val : ℤ))) : ℤ) : ℤ_[2]) := by
          push_cast; rfl
        have h2dvd : ((2 : ℕ) : ℤ) ∣ (((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ) -
            ((z.1.val : ℤ) + ∑ r : Fin N, ((u r).val : ℤ) * ((z.2 r).val : ℤ))) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp
        obtain ⟨k_c, hk_c⟩ := h2dvd
        refine ⟨(k_c : ℤ_[2]), ?_⟩
        have hcast : (((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ_[2]) -
            ((z.1.val : ℤ_[2]) + ∑ r : Fin N, ((u r).val : ℤ_[2]) * ((z.2 r).val : ℤ_[2]))) =
            2 * (k_c : ℤ_[2]) := by
          rw [hres, hk_c]; push_cast; rfl
        linear_combination hcast
      have hmod_w : ∀ s : Fin N, ∃ q_w : ℤ_[2],
          (((Dtildeᵀ *ᵥ z.2) s).val : ℤ_[2]) =
            (∑ r : Fin N, ((Dtilde r s).val : ℤ_[2]) * ((z.2 r).val : ℤ_[2])) + 2 * q_w := by
        intro s
        have h2dvd : ((2 : ℕ) : ℤ) ∣ ((((Dtildeᵀ *ᵥ z.2) s).val : ℤ) -
            ∑ r : Fin N, ((Dtilde r s).val : ℤ) * ((z.2 r).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp [Matrix.mulVec, dotProduct]
        obtain ⟨k_w, hk_w⟩ := h2dvd
        refine ⟨(k_w : ℤ_[2]), ?_⟩
        have hcast : ((((Dtildeᵀ *ᵥ z.2) s).val : ℤ_[2]) -
            ∑ r : Fin N, ((Dtilde r s).val : ℤ_[2]) * ((z.2 r).val : ℤ_[2])) =
            2 * (k_w : ℤ_[2]) := by
          exact_mod_cast hk_w
        linear_combination hcast
      obtain ⟨q_c, hq_c⟩ := hmod_c
      choose q_w hq_w using hmod_w
      have hpoly_diff :
          (MvPolynomial.C (2 * (z.1.val : ℤ_[2])) +
            ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * F₂ r) -
          (MvPolynomial.C (2 * ((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ_[2])) +
            ∑ s : Fin N, MvPolynomial.C (((Dtildeᵀ *ᵥ z.2) s).val : ℤ_[2]) * MvPolynomial.X s) =
          MvPolynomial.C (4 : ℤ_[2]) *
            MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * qr r) - q_c) +
          (∑ s : Fin N, (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X s) *
            MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * drs r s) - q_w s)) +
          ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * Rr r := by
        simp_rw [hFr_eq, hq_c, hq_w]
        simp only [map_add, map_sub, map_mul, map_sum, map_ofNat]
        simp only [mul_add, mul_sub, add_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
        conv_lhs =>
          rw [Finset.sum_comm (f := fun r s ↦
            MvPolynomial.C ((z.2 r).val : ℤ_[2]) * MvPolynomial.C ((Dtilde r s).val : ℤ_[2]) *
              MvPolynomial.X s)]
          rw [Finset.sum_comm (f := fun r s ↦
            MvPolynomial.C ((z.2 r).val : ℤ_[2]) * 2 * MvPolynomial.C (drs r s) * MvPolynomial.X s)]
        simp only [mul_comm _ (MvPolynomial.X _),
          mul_comm (MvPolynomial.C ((z.2 _).val : ℤ_[2]))
            (MvPolynomial.C ((Dtilde _ _).val : ℤ_[2]))]
        have hsum_u :
            ∑ x : Fin N, (2 : MvPolynomial (Fin N) ℤ_[2]) *
              MvPolynomial.C ((u x).val : ℤ_[2]) * MvPolynomial.C ((z.2 x).val : ℤ_[2]) =
            ∑ x : Fin N, MvPolynomial.C ((z.2 x).val : ℤ_[2]) *
              2 * MvPolynomial.C ((u x).val : ℤ_[2]) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_u]
        ring_nf
      have heq_sub :
          (⟨orbitEvalAlgHom pts
            ((MvPolynomial.C (2 * (z.1.val : ℤ_[2])) +
                ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * F₂ r) -
              (MvPolynomial.C (2 * ((z.1 + ∑ r : Fin N, u r * z.2 r).val : ℤ_[2])) +
                ∑ s : Fin N, MvPolynomial.C (((Dtildeᵀ *ᵥ z.2) s).val : ℤ_[2]) * MvPolynomial.X s)),
            ⟨_, rfl⟩⟩ : A) =
          ⟨orbitEvalAlgHom pts
            (MvPolynomial.C (4 : ℤ_[2]) *
              MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * qr r) - q_c) +
            (∑ s : Fin N, (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X s) *
              MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * drs r s) - q_w s)) +
            ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * Rr r), ⟨_, rfl⟩⟩ :=
        Subtype.ext (funext fun i ↦ congrFun (congrArg (orbitEvalAlgHom pts) hpoly_diff) i)
      rw [heq_sub]
      have heq_A :
          (⟨orbitEvalAlgHom pts
            (MvPolynomial.C (4 : ℤ_[2]) *
              MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * qr r) - q_c) +
            (∑ s : Fin N, (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X s) *
              MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * drs r s) - q_w s)) +
            ∑ r : Fin N, MvPolynomial.C ((z.2 r).val : ℤ_[2]) * Rr r), ⟨_, rfl⟩⟩ : A) =
          ⟨orbitEvalAlgHom pts (MvPolynomial.C (4 : ℤ_[2])), ⟨_, rfl⟩⟩ *
            ⟨orbitEvalAlgHom pts
              (MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * qr r) - q_c)), ⟨_, rfl⟩⟩ +
          (∑ s : Fin N,
            ⟨orbitEvalAlgHom pts (MvPolynomial.C (2 : ℤ_[2]) * MvPolynomial.X s), ⟨_, rfl⟩⟩ *
              ⟨orbitEvalAlgHom pts
                (MvPolynomial.C ((∑ r : Fin N, ((z.2 r).val : ℤ_[2]) * drs r s) - q_w s)),
                ⟨_, rfl⟩⟩) +
          ∑ r : Fin N,
            ⟨orbitEvalAlgHom pts (MvPolynomial.C ((z.2 r).val : ℤ_[2])), ⟨_, rfl⟩⟩ *
              ⟨orbitEvalAlgHom pts (Rr r), ⟨_, rfl⟩⟩ := by
        refine Subtype.ext ?_
        simp [map_add, map_mul, map_sum]
      rw [heq_A]
      refine Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmem_m2_four)
          (Ideal.sum_mem _ fun s _ ↦ Ideal.mul_mem_right _ _ (hmem_m2_two_X s)))
        (Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ (hmem_m2_of_span_sq (Rr r) (hRr_mem r)))
    have hgoal_mem :
        ((restrictCyclicPerm A hpres ⟨orbitEvalAlgHom pts (liftPoly z), ⟨liftPoly z, rfl⟩⟩ -
          ⟨orbitEvalAlgHom pts (liftPoly (cotangentLiftMap u Dtildeᵀ z)),
            ⟨liftPoly (cotangentLiftMap u Dtildeᵀ z), rfl⟩⟩ : A)) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      have heq_goal :
          ((restrictCyclicPerm A hpres ⟨orbitEvalAlgHom pts (liftPoly z), ⟨liftPoly z, rfl⟩⟩ -
            ⟨orbitEvalAlgHom pts (liftPoly (cotangentLiftMap u Dtildeᵀ z)),
              ⟨liftPoly (cotangentLiftMap u Dtildeᵀ z), rfl⟩⟩ : A)) =
          ⟨orbitEvalAlgHom pts
            (MvPolynomial.bind₁ F₂ (liftPoly z) -
              liftPoly (cotangentLiftMap u Dtildeᵀ z)), ⟨_, rfl⟩⟩ := by
        refine Subtype.ext (funext fun i ↦ ?_)
        simp only [Subalgebra.coe_sub, orbitEvalAlgHom_apply, map_sub]
        change MvPolynomial.eval (pts (i + 1)) (liftPoly z) -
            MvPolynomial.eval (pts i) (liftPoly (cotangentLiftMap u Dtildeᵀ z)) =
          MvPolynomial.eval (pts i) (MvPolynomial.bind₁ F₂ (liftPoly z)) -
            MvPolynomial.eval (pts i) (liftPoly (cotangentLiftMap u Dtildeᵀ z))
        congr 1
        rw [hstep i]
        induction liftPoly z using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p c hp => simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, hp]
      rw [heq_goal]
      exact hdiff_mem
    exact hgoal_mem

end CotangentOrder

end Papers.arxiv_2310_07404
