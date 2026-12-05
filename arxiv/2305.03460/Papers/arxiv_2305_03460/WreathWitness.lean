module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On a polynomial
   bound for the orbital diameter of primitive affine groups", arXiv:2305.03460 (v1),
   https://arxiv.org/abs/2305.03460v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03460.OrbitalDigraph

/-!
# Imprimitive Irreducible Wreath-Product Affine Witness $C_2 \wr C_p$

This module constructs under standard Lean axioms the infinite family of finite primitive affine
permutation groups $\mathbb{F}_p^p \rtimes (C_2 \wr C_p)$ for odd primes $p$ from Saveliy V.
Skresanov, *On a polynomial bound for the orbital diameter of primitive affine groups*
(`arXiv:2305.03460v1`, `main.tex`, Section 1 lines 77–79). All
public declarations live in `namespace Papers.arxiv_2305_03460`:

1. **Signed cyclic wreath-product subgroup $C_2 \wr C_p \le \mathrm{GL}_p(\mathbb{F}_p)$**:
   `Papers.arxiv_2305_03460.signedCyclicWreathSubgroup`, order-$p$ cyclic coordinate shift
   `Papers.arxiv_2305_03460.cyclicShiftGL` ($p \mid |C_2 \wr C_p|$), and single-coordinate sign
   flips `Papers.arxiv_2305_03460.coordSignFlipGL`, together with imprimitivity on coordinate
   lines, irreducibility and affine primitivity for odd primes $p$, and sharpness at $p = 2$.
2. **Lee-weight quadratic orbital diameter lower bound**:
   $p(p - 1)/2 \le \overrightarrow{\mathrm{diam}}(\mathbb{F}_p^p, C_2 \wr C_p)$ for odd primes
   $p$, plus the concrete joint-hypothesis non-vacuity witness at $p = 3$.
3. **Canonical wreath-product isomorphism**: multiplicative isomorphism identifying
   `TauCeti.PermutationWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (Fin p))
   (Multiplicative (Fin p))` with `Papers.arxiv_2305_03460.signedCyclicWreathSubgroup p`,
   yielding $|C_2 \wr C_p| = 2^p \cdot p$.

## Main declarations

- `Papers.arxiv_2305_03460.signedCyclicWreathSubgroup`, `signedCyclicWreathSubgroup_def`,
  `mem_signedCyclicWreathSubgroup_iff`
- `Papers.arxiv_2305_03460.cyclicShiftGL`, `cyclicShiftGL_def`, `cyclicShiftGL_smul_apply`,
  `cyclicShiftGL_coe_apply`, `cyclicShiftGL_inv_smul_apply`, `cyclicShiftGL_pow_smul_apply`,
  `cyclicShiftGL_mem_signedCyclicWreathSubgroup`, `orderOf_cyclicShiftGL`,
  `prime_dvd_card_signedCyclicWreathSubgroup`
- `Papers.arxiv_2305_03460.coordSignFlipGL`, `coordSignFlipGL_def`, `coordSignFlipGL_smul`,
  `coordSignFlipGL_coe_apply`, `coordSignFlipGL_mem_signedCyclicWreathSubgroup`
- `Papers.arxiv_2305_03460.map_span_single_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.not_isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup_two`,
  `Papers.arxiv_2305_03460.isPreprimitive_semidirectSubgroup_signedCyclicWreathSubgroup`
- `Papers.arxiv_2305_03460.quadratic_le_affineOrbitalDiam_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.three_le_affineOrbitalDiam_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.one_lt_affineOrbitalDiam_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.witness_signedCyclicWreathSubgroup_three`
- `Papers.arxiv_2305_03460.signedCyclicWreathSubgroupMulEquiv`,
  `Papers.arxiv_2305_03460.signedCyclicWreathSubgroupMulEquiv_smul_apply`,
  `Papers.arxiv_2305_03460.card_signedCyclicWreathSubgroup`

## Source correspondence

- `main.tex` (`arXiv:2305.03460v1`), Section 1 (`lines 77–79`):
  irreducible imprimitive action of $G = C_2 \wr C_p$ on $V = \mathbb{F}_p^p$ for odd primes $p$
  and quadratic directed orbital diameter lower bound
  $p(p - 1)/2 \le \overrightarrow{\mathrm{diam}}(V, G)$ —
  `Papers.arxiv_2305_03460.signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.map_span_single_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.isPreprimitive_semidirectSubgroup_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.quadratic_le_affineOrbitalDiam_signedCyclicWreathSubgroup`,
  `Papers.arxiv_2305_03460.signedCyclicWreathSubgroupMulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03460

open AffineGeneralLinearGroup
open scoped BigOperators Pointwise

/-! ### 1. Imprimitive irreducible wreath-product group $C_2 \wr C_p$ -/

section SignedCyclicWreathSubgroup

/-- The signed cyclic wreath-product linear subgroup $C_2 \wr C_p \le \mathrm{GL}_p(\mathbb{F}_p)$
acting on $\mathrm{Fin}\, p \to \mathbb{Z}/p\mathbb{Z}$ by signed cyclic coordinate shifts
$(g \cdot v)_i = \varepsilon_i v(i + s)$ with $s \in \mathrm{Fin}\, p$ and
$\varepsilon_i \in \{1, -1\}$. -/
def signedCyclicWreathSubgroup (p : ℕ) [Fact p.Prime] :
    Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p)) where
  carrier := {g | ∃ (s : Fin p) (ε : Fin p → ZMod p),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ (v : Fin p → ZMod p) (i : Fin p), (g • v) i = ε i * v (i + s)}
  one_mem' := ⟨0, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun v i ↦ by simp⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    obtain ⟨s₁, ε₁, hε₁, hg₁_eq⟩ := hg₁
    obtain ⟨s₂, ε₂, hε₂, hg₂_eq⟩ := hg₂
    refine ⟨s₁ + s₂, fun i ↦ ε₁ i * ε₂ (i + s₁), fun i ↦ ?_, fun v i ↦ ?_⟩
    · rcases hε₁ i with h1 | h1 <;> rcases hε₂ (i + s₁) with h2 | h2 <;> simp [h1, h2]
    · rw [mul_smul, hg₁_eq, hg₂_eq, mul_assoc, add_assoc]
  inv_mem' {g} hg := by
    obtain ⟨s, ε, hε, hg_eq⟩ := hg
    refine ⟨-s, fun i ↦ ε (i - s), fun i ↦ hε (i - s), fun v i ↦ ?_⟩
    have hsq : ε (i - s) * ε (i - s) = 1 := by
      rcases hε (i - s) with h1 | h1 <;> simp [h1]
    have hval : v (i - s) = ε (i - s) * (g⁻¹ • v) i := by
      calc
        v (i - s) = (g • (g⁻¹ • v)) (i - s) := by rw [smul_inv_smul]
        _ = ε (i - s) * (g⁻¹ • v) (i - s + s) := hg_eq (g⁻¹ • v) (i - s)
        _ = ε (i - s) * (g⁻¹ • v) i := by rw [sub_add_cancel]
    calc
      (g⁻¹ • v) i = 1 * (g⁻¹ • v) i := (one_mul _).symm
      _ = (ε (i - s) * ε (i - s)) * (g⁻¹ • v) i := by rw [hsq]
      _ = ε (i - s) * (ε (i - s) * (g⁻¹ • v) i) := mul_assoc _ _ _
      _ = ε (i - s) * v (i - s) := by rw [← hval]
      _ = ε (i - s) * v (i + -s) := by rw [sub_eq_add_neg]

/-- Underlying carrier characterization of `signedCyclicWreathSubgroup p`. -/
theorem signedCyclicWreathSubgroup_def (p : ℕ) [Fact p.Prime] :
    (signedCyclicWreathSubgroup p :
      Set (LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p))) =
      {g | ∃ (s : Fin p) (ε : Fin p → ZMod p),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ (v : Fin p → ZMod p) (i : Fin p), (g • v) i = ε i * v (i + s)} := by rfl

/-- Membership characterization for `signedCyclicWreathSubgroup p`. -/
@[simp, grind =] theorem mem_signedCyclicWreathSubgroup_iff {p : ℕ} [Fact p.Prime]
    {g : LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p)} :
    g ∈ signedCyclicWreathSubgroup p ↔
      ∃ (s : Fin p) (ε : Fin p → ZMod p),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ (v : Fin p → ZMod p) (i : Fin p), (g • v) i = ε i * v (i + s) := by rfl

/-- Cyclic coordinate shift in $\mathrm{GL}_p(\mathbb{F}_p)$ sending $v$ to $i \mapsto v(i + 1)$. -/
def cyclicShiftGL (p : ℕ) [Fact p.Prime] :
    LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v i ↦ v (i + 1)
      invFun := fun v i ↦ v (i - 1)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Coordinatewise scalar-action definition of `cyclicShiftGL p`. -/
theorem cyclicShiftGL_def (p : ℕ) [Fact p.Prime] (v : Fin p → ZMod p) (i : Fin p) :
    (cyclicShiftGL p • v) i = v (i + 1) := by rfl

/-- Coordinatewise scalar-action evaluation of `cyclicShiftGL p`. -/
@[simp, grind =] theorem cyclicShiftGL_smul_apply (p : ℕ) [Fact p.Prime] (v : Fin p → ZMod p)
    (i : Fin p) : (cyclicShiftGL p • v) i = v (i + 1) := by rfl

/-- Coordinatewise linear-map evaluation of `cyclicShiftGL p`. -/
@[simp, grind =] theorem cyclicShiftGL_coe_apply (p : ℕ) [Fact p.Prime] (v : Fin p → ZMod p)
    (i : Fin p) :
    (cyclicShiftGL p : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p)) v i = v (i + 1) := by rfl

/-- Coordinatewise scalar-action evaluation of `(cyclicShiftGL p)⁻¹`. -/
@[simp, grind =] theorem cyclicShiftGL_inv_smul_apply (p : ℕ) [Fact p.Prime] (v : Fin p → ZMod p)
    (i : Fin p) : ((cyclicShiftGL p)⁻¹ • v) i = v (i - 1) := by rfl

/-- Iterated powers `(cyclicShiftGL p) ^ n` shift coordinates by `n • (1 : Fin p)`. -/
theorem cyclicShiftGL_pow_smul_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (v : Fin p → ZMod p)
    (i : Fin p) : ((cyclicShiftGL p ^ n) • v) i = v (i + n • (1 : Fin p)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, cyclicShiftGL_smul_apply, ih (i + 1), succ_nsmul]; congr 1; abel

/-- The cyclic coordinate shift `cyclicShiftGL p` belongs to `signedCyclicWreathSubgroup p`. -/
theorem cyclicShiftGL_mem_signedCyclicWreathSubgroup (p : ℕ) [Fact p.Prime] :
    cyclicShiftGL p ∈ signedCyclicWreathSubgroup p :=
  mem_signedCyclicWreathSubgroup_iff.mpr ⟨1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun v i ↦ by simp⟩

private lemma fin_val_nsmul_one (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, (n • (1 : Fin p)).val = n % p
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul, Fin.val_add, fin_val_nsmul_one p n, Fin.val_one',
      Nat.mod_add_mod, Nat.add_mod_mod]

/-- For every prime $p$, the cyclic coordinate shift `cyclicShiftGL p` has multiplicative order $p$
in $\mathrm{GL}_p(\mathbb{F}_p)$. -/
theorem orderOf_cyclicShiftGL (p : ℕ) [hp : Fact p.Prime] :
    orderOf (cyclicShiftGL p) = p := by
  refine orderOf_eq_prime ?_ ?_
  · refine Units.ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_)
    change ((cyclicShiftGL p ^ p) • v) i = v i
    have hp0 : p • (1 : Fin p) = 0 := by
      ext
      rw [fin_val_nsmul_one, Nat.mod_self, Fin.val_zero]
    rw [cyclicShiftGL_pow_smul_apply, hp0, add_zero]
  · intro h1
    let e₁ : Fin p → ZMod p := Pi.single 1 1
    have hEq : (cyclicShiftGL p • e₁) 0 =
        ((1 : LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p)) • e₁) 0 := by
      rw [h1]
    have h01 : (0 : Fin p) ≠ 1 := by
      intro h01_eq
      have hval := congrArg Fin.val h01_eq
      simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hp.out.one_lt] at hval
      omega
    simp only [cyclicShiftGL_smul_apply, zero_add, one_smul, e₁,
      Pi.single_eq_same, Pi.single_eq_of_ne h01] at hEq
    exact one_ne_zero hEq

/-- For every prime $p$, $p$ divides the order of `signedCyclicWreathSubgroup p`. -/
theorem prime_dvd_card_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime] :
    p ∣ Nat.card (signedCyclicWreathSubgroup p) := by
  have hdvd : orderOf (cyclicShiftGL p) ∣ Nat.card (signedCyclicWreathSubgroup p) :=
    (signedCyclicWreathSubgroup p).orderOf_dvd_natCard
      (cyclicShiftGL_mem_signedCyclicWreathSubgroup p)
  rwa [orderOf_cyclicShiftGL p] at hdvd

/-- Single-coordinate sign flip in $\mathrm{GL}_p(\mathbb{F}_p)$ negating coordinate `k` and fixing
every coordinate $j \ne k$. -/
def coordSignFlipGL (p : ℕ) [Fact p.Prime] (k : Fin p) :
    LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v ↦ Function.update v k (-v k)
      invFun := fun v ↦ Function.update v k (-v k)
      left_inv := fun v ↦ funext fun i ↦ by by_cases hi : i = k <;> simp [hi]
      right_inv := fun v ↦ funext fun i ↦ by by_cases hi : i = k <;> simp [hi]
      map_add' := fun x y ↦ funext fun i ↦ by
        by_cases hi : i = k
        · subst hi; simp only [Pi.add_apply, Function.update_self]; ring
        · simp [hi]
      map_smul' := fun c x ↦ funext fun i ↦ by
        by_cases hi : i = k
        · subst hi
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.update_self]; ring
        · simp [hi] }

/-- Pointwise scalar-action definition of `coordSignFlipGL p k`. -/
theorem coordSignFlipGL_def (p : ℕ) [Fact p.Prime] (k : Fin p) (v : Fin p → ZMod p) :
    coordSignFlipGL p k • v = Function.update v k (-v k) := by rfl

/-- Scalar-action evaluation of `coordSignFlipGL p k`. -/
@[simp, grind =] theorem coordSignFlipGL_smul (p : ℕ) [Fact p.Prime] (k : Fin p)
    (v : Fin p → ZMod p) : coordSignFlipGL p k • v = Function.update v k (-v k) := by rfl

/-- Linear-map evaluation of `coordSignFlipGL p k`. -/
@[simp, grind =] theorem coordSignFlipGL_coe_apply (p : ℕ) [Fact p.Prime] (k : Fin p)
    (v : Fin p → ZMod p) :
    (coordSignFlipGL p k : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p)) v =
      Function.update v k (-v k) := by rfl

/-- Every single-coordinate sign flip `coordSignFlipGL p k` belongs to
`signedCyclicWreathSubgroup p`. -/
theorem coordSignFlipGL_mem_signedCyclicWreathSubgroup (p : ℕ) [Fact p.Prime] (k : Fin p) :
    coordSignFlipGL p k ∈ signedCyclicWreathSubgroup p := by
  rw [mem_signedCyclicWreathSubgroup_iff]
  refine ⟨0, fun i ↦ if i = k then -1 else 1, fun i ↦ ?_, fun v i ↦ ?_⟩
  · by_cases hi : i = k <;> simp [hi]
  · by_cases hi : i = k <;> simp [hi]

/-- Linear imprimitivity of `signedCyclicWreathSubgroup p` on `Fin p → ZMod p`: every element
$g \in C_2 \wr C_p$ maps each one-dimensional coordinate subspace $\mathbb{F}_p e_k$ onto a
one-dimensional coordinate subspace $\mathbb{F}_p e_{k'}$. -/
theorem map_span_single_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime]
    {g : LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p)}
    (hg : g ∈ signedCyclicWreathSubgroup p) (k : Fin p) :
    ∃ k' : Fin p,
      Submodule.map (g : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p))
        (ZMod p ∙ (Pi.single k 1 : Fin p → ZMod p)) =
      (ZMod p ∙ (Pi.single k' 1 : Fin p → ZMod p)) := by
  obtain ⟨s, ε, hε, hg_eq⟩ := mem_signedCyclicWreathSubgroup_iff.mp hg
  refine ⟨k - s, ?_⟩
  have hge :
      (g : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p)) (Pi.single k 1 : Fin p → ZMod p) =
        ε (k - s) • (Pi.single (k - s) 1 : Fin p → ZMod p) := by
    ext i
    change (g • (Pi.single k 1 : Fin p → ZMod p)) i =
      (ε (k - s) • (Pi.single (k - s) 1 : Fin p → ZMod p)) i
    rw [hg_eq, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = k - s
    · subst hi
      simp [sub_add_cancel]
    · have his : i + s ≠ k := fun hEq ↦ hi (eq_sub_of_add_eq hEq)
      simp [hi, his]
  have hε_ne : ε (k - s) ≠ 0 := by
    rcases hε (k - s) with h1 | h1 <;> rw [h1]
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  rw [Submodule.map_span, Set.image_singleton, hge]
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff]
  have hmem := Submodule.smul_mem
    (ZMod p ∙ ε (k - s) • (Pi.single (k - s) 1 : Fin p → ZMod p)) (ε (k - s))⁻¹
    (Submodule.mem_span_singleton_self _)
  rwa [inv_smul_smul₀ hε_ne] at hmem

private lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h20
  have h2cast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
  rcases (Nat.dvd_prime Nat.prime_two).mp ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2cast) with
      rfl | rfl
  · exact hp.out.ne_one rfl
  · exact hp2 rfl

/-- For every odd prime $p$ (`p ≠ 2`), the signed cyclic wreath-product subgroup
`signedCyclicWreathSubgroup p` acts irreducibly on `Fin p → ZMod p`. -/
theorem isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    IsIrreducibleLinearSubgroup (signedCyclicWreathSubgroup p) := by
  rw [isIrreducibleLinearSubgroup_iff]
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun h 0)⟩, fun W hInv ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra! hall
      exact hW (eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot (ZMod p)).mpr (hall y hy))
    obtain ⟨i₀, hwi₀⟩ := Function.ne_iff.mp hw0
    have hflip_mem : coordSignFlipGL p i₀ • w ∈ W :=
      hInv _ (coordSignFlipGL_mem_signedCyclicWreathSubgroup p i₀) w hwW
    have hdiff_mem : w - coordSignFlipGL p i₀ • w ∈ W := W.sub_mem hwW hflip_mem
    have hdiff_eq :
        w - coordSignFlipGL p i₀ • w =
          ((2 : ZMod p) * w i₀) • (Pi.single i₀ 1 : Fin p → ZMod p) := funext fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [Pi.sub_apply, coordSignFlipGL_smul, Function.update_self, sub_neg_eq_add,
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, two_mul]
      · simp [coordSignFlipGL_smul, hi]
    rw [hdiff_eq] at hdiff_mem
    have hcoef_ne : (2 : ZMod p) * w i₀ ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) hwi₀
    have hei₀ : (Pi.single i₀ 1 : Fin p → ZMod p) ∈ W := by
      simpa only [inv_smul_smul₀ hcoef_ne] using W.smul_mem ((2 : ZMod p) * w i₀)⁻¹ hdiff_mem
    have he_all : ∀ j : Fin p, (Pi.single j 1 : Fin p → ZMod p) ∈ W := fun j ↦ by
      let n : ℕ := (i₀ - j).val
      have hpow_mem : cyclicShiftGL p ^ n ∈ signedCyclicWreathSubgroup p :=
        (signedCyclicWreathSubgroup p).pow_mem (cyclicShiftGL_mem_signedCyclicWreathSubgroup p) n
      have himg_mem : (cyclicShiftGL p ^ n) • (Pi.single i₀ 1 : Fin p → ZMod p) ∈ W :=
        hInv _ hpow_mem _ hei₀
      have himg_eq :
          (cyclicShiftGL p ^ n) • (Pi.single i₀ 1 : Fin p → ZMod p) =
            (Pi.single j 1 : Fin p → ZMod p) := by
        ext i
        rw [cyclicShiftGL_pow_smul_apply]
        have hn : n • (1 : Fin p) = i₀ - j := by
          ext
          rw [fin_val_nsmul_one, Nat.mod_eq_of_lt (i₀ - j).isLt]
        rw [hn]
        by_cases hij : i = j
        · subst hij
          simp [add_sub_cancel]
        · have hne : i + (i₀ - j) ≠ i₀ := by
            intro hEq
            apply hij
            calc
              i = i + (i₀ - j) - (i₀ - j) := (add_sub_cancel_right i (i₀ - j)).symm
              _ = i₀ - (i₀ - j) := by rw [hEq]
              _ = j := sub_sub_cancel i₀ j
          simp [hij, hne]
      exact himg_eq ▸ himg_mem
    have hx_eq : x = ∑ j : Fin p, x j • (Pi.single j 1 : Fin p → ZMod p) := by
      ext i
      simp [Pi.single_apply]
    rw [hx_eq]
    exact W.sum_mem fun j _ ↦ W.smul_mem (x j) (he_all j)

/-- Sharpness of the odd-prime hypothesis `p ≠ 2`: at $p = 2$, `signedCyclicWreathSubgroup 2` acts
reducibly on `Fin 2 → ZMod 2` because the diagonal line $\{(0, 0), (1, 1)\}$ is invariant. -/
theorem not_isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup_two :
    ¬ IsIrreducibleLinearSubgroup (signedCyclicWreathSubgroup 2) := by
  intro hIrr
  obtain ⟨_, hSub⟩ := (isIrreducibleLinearSubgroup_iff _).mp hIrr
  let dVec : Fin 2 → ZMod 2 := fun _ ↦ 1
  let W : Submodule (ZMod 2) (Fin 2 → ZMod 2) := ZMod 2 ∙ dVec
  have hInv : ∀ g ∈ signedCyclicWreathSubgroup 2, ∀ w ∈ W, g • w ∈ W := by
    intro g hg w hw
    obtain ⟨s, ε, hε, hg_eq⟩ := mem_signedCyclicWreathSubgroup_iff.mp hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hgd : g • (c • dVec) = c • dVec := by
      ext i
      rw [hg_eq]
      have hε1 : ε i = 1 := by
        rcases hε i with h1 | h1
        · exact h1
        · exact h1.trans (by decide : (-1 : ZMod 2) = 1)
      simp [dVec, hε1]
    rw [hgd]
    exact Submodule.smul_mem W c (Submodule.mem_span_singleton_self dVec)
  rcases hSub W hInv with hbot | htop
  · have hd : dVec ∈ W := Submodule.mem_span_singleton_self dVec
    rw [hbot, Submodule.mem_bot] at hd
    exact one_ne_zero (congrFun hd 0)
  · have he₀ : (Pi.single 0 1 : Fin 2 → ZMod 2) ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₀
    have hc0 : c = 1 := by simpa [dVec] using congrFun hc 0
    have hc1 : c = 0 := by simpa [dVec] using congrFun hc 1
    exact one_ne_zero (hc0.symm.trans hc1)

/-- For every odd prime $p$ (`p ≠ 2`), the affine semidirect group
`semidirectSubgroup (signedCyclicWreathSubgroup p)` acts preprimitively on `Fin p → ZMod p`. -/
theorem isPreprimitive_semidirectSubgroup_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    MulAction.IsPreprimitive
      (semidirectSubgroup (signedCyclicWreathSubgroup p)) (Fin p → ZMod p) :=
  isPreprimitive_semidirectSubgroup (isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup hp2)

/-! ### 2. Lee-weight subadditivity and quadratic orbital diameter lower bound -/

private def leeWeight (p : ℕ) (x : ZMod p) : ℕ := min x.val (p - x.val)

private def leeSum (p : ℕ) (v : Fin p → ZMod p) : ℕ := ∑ i : Fin p, leeWeight p (v i)

private lemma leeWeight_zero (p : ℕ) : leeWeight p 0 = 0 := by simp [leeWeight]

private lemma leeWeight_one (p : ℕ) [hp : Fact p.Prime] : leeWeight p 1 = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hval : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.out.one_lt]
  simp only [leeWeight, hval]; omega

private lemma leeWeight_neg_one (p : ℕ) [hp : Fact p.Prime] : leeWeight p (-1) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hneg : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    have hadd : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      rw [show p - 1 + 1 = p by omega, CharP.cast_eq_zero]
    rw [Nat.cast_add, Nat.cast_one] at hadd
    exact neg_eq_of_add_eq_zero_left hadd
  have hval : (-1 : ZMod p).val = p - 1 := by rw [hneg, ZMod.val_natCast_of_lt (by omega)]
  simp only [leeWeight, hval]; omega

private lemma leeWeight_add_le (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    leeWeight p (x + y) ≤ leeWeight p x + leeWeight p y := by
  have hx : x.val < p := ZMod.val_lt x
  have hy : y.val < p := ZMod.val_lt y
  by_cases hlt : x.val + y.val < p
  · simp only [leeWeight, ZMod.val_add_of_lt hlt]; omega
  · simp only [leeWeight, ZMod.val_add_of_le (Nat.le_of_not_lt hlt)]; omega

private lemma leeSum_zero (p : ℕ) : leeSum p 0 = 0 := by simp [leeSum, leeWeight_zero]

private lemma leeSum_add_le (p : ℕ) [Fact p.Prime] (x y : Fin p → ZMod p) :
    leeSum p (x + y) ≤ leeSum p x + leeSum p y := by
  rw [leeSum, leeSum, leeSum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ leeWeight_add_le p (x i) (y i)

private lemma leeSum_le_one_of_mem_orbit_single_zero (p : ℕ) [Fact p.Prime]
    {u : Fin p → ZMod p}
    (hu : u ∈ MulAction.orbit (signedCyclicWreathSubgroup p)
      (Pi.single 0 1 : Fin p → ZMod p) ∪ {0}) :
    leeSum p u ≤ 1 := by
  rcases hu with horb | h0
  · obtain ⟨⟨g, hg⟩, rfl⟩ := horb
    obtain ⟨s, ε, hε, hg_eq⟩ := mem_signedCyclicWreathSubgroup_iff.mp hg
    have hsum :
        leeSum p ((⟨g, hg⟩ : signedCyclicWreathSubgroup p) •
            (Pi.single 0 1 : Fin p → ZMod p)) = leeWeight p (ε (-s)) := by
      rw [leeSum]
      refine (Finset.sum_eq_single (-s) ?_ ?_).trans ?_
      · intro i _ his
        change leeWeight p ((g • (Pi.single 0 1 : Fin p → ZMod p)) i) = 0
        have his0 : i + s ≠ 0 := fun hEq ↦ his (eq_neg_of_add_eq_zero_left hEq)
        rw [hg_eq, Pi.single_eq_of_ne his0, mul_zero, leeWeight_zero]
      · exact fun hns ↦ (hns (Finset.mem_univ (-s))).elim
      · change leeWeight p ((g • (Pi.single 0 1 : Fin p → ZMod p)) (-s)) = leeWeight p (ε (-s))
        rw [hg_eq, neg_add_cancel, Pi.single_eq_same, mul_one]
    rw [hsum]
    rcases hε (-s) with h1 | h1 <;> rw [h1]
    · exact (leeWeight_one p).le
    · exact (leeWeight_neg_one p).le
  · rw [Set.mem_singleton_iff.mp h0, leeSum_zero]; exact Nat.zero_le 1

private lemma leeSum_le_of_mem_nsmul_orbit_single_zero (p : ℕ) [Fact p.Prime] :
    ∀ {m : ℕ} {v : Fin p → ZMod p},
      v ∈ m • (MulAction.orbit (signedCyclicWreathSubgroup p)
          (Pi.single 0 1 : Fin p → ZMod p) ∪ {0}) → leeSum p v ≤ m
  | 0, v, hv => by rw [zero_nsmul, Set.mem_zero] at hv; rw [hv, leeSum_zero]
  | m + 1, v, hv => by
    rw [succ_nsmul] at hv; obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hv
    exact (leeSum_add_le p a b).trans
      (Nat.add_le_add (leeSum_le_of_mem_nsmul_orbit_single_zero p ha)
        (leeSum_le_one_of_mem_orbit_single_zero p hb))

/-- **Quadratic orbital diameter lower bound for $C_2 \wr C_p$**: for every odd prime $p$
(`p ≠ 2`), the directed orbital diameter of `signedCyclicWreathSubgroup p` on `Fin p → ZMod p` is
at least $p(p - 1)/2$. -/
theorem quadratic_le_affineOrbitalDiam_signedCyclicWreathSubgroup {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    p * (p - 1) / 2 ≤ affineOrbitalDiam (signedCyclicWreathSubgroup p) := by
  have hG : IsIrreducibleLinearSubgroup (signedCyclicWreathSubgroup p) :=
    isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup hp2
  let e₀ : Fin p → ZMod p := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod p)) (by simpa [e₀] using congrFun h (0 : Fin p))
  have huniv :
      affineOrbitalDiam (signedCyclicWreathSubgroup p) •
        (MulAction.orbit (signedCyclicWreathSubgroup p) e₀ ∪ {0}) = Set.univ :=
    (affineOrbitalDiam_le_iff_forall_orbit_sumset hG
      (affineOrbitalDiam (signedCyclicWreathSubgroup p))).mp le_rfl e₀ he₀
  let target : Fin p → ZMod p := fun _ ↦ (((p - 1) / 2 : ℕ) : ZMod p)
  have hmem :
      target ∈ affineOrbitalDiam (signedCyclicWreathSubgroup p) •
        (MulAction.orbit (signedCyclicWreathSubgroup p) e₀ ∪ {0}) :=
    huniv ▸ Set.mem_univ target
  have hle : leeSum p target ≤ affineOrbitalDiam (signedCyclicWreathSubgroup p) :=
    leeSum_le_of_mem_nsmul_orbit_single_zero p hmem
  have hp_odd : p % 2 = 1 :=
    (Nat.Prime.eq_two_or_odd hp.out).resolve_left hp2
  have hp_two : 2 ≤ p := hp.out.two_le
  have hval : (((p - 1) / 2 : ℕ) : ZMod p).val = (p - 1) / 2 :=
    ZMod.val_natCast_of_lt (by omega)
  have hweight : leeWeight p (((p - 1) / 2 : ℕ) : ZMod p) = (p - 1) / 2 := by
    simp only [leeWeight, hval]; omega
  have htarget_sum : leeSum p target = p * (p - 1) / 2 := by
    simp only [leeSum, target, hweight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact (Nat.mul_div_assoc p ⟨(p - 1) / 2, by omega⟩).symm
  rwa [htarget_sum] at hle

/-- For every odd prime $p$ (`p ≠ 2`), the directed orbital diameter of
`signedCyclicWreathSubgroup p` on `Fin p → ZMod p` is at least $3$. -/
theorem three_le_affineOrbitalDiam_signedCyclicWreathSubgroup {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) : 3 ≤ affineOrbitalDiam (signedCyclicWreathSubgroup p) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hprod : 6 ≤ p * (p - 1) := by simpa using Nat.mul_le_mul hp3 (by omega : 2 ≤ p - 1)
  exact (show 3 ≤ p * (p - 1) / 2 by omega).trans
    (quadratic_le_affineOrbitalDiam_signedCyclicWreathSubgroup hp2)

/-- For every odd prime $p$ (`p ≠ 2`), `signedCyclicWreathSubgroup p` has directed orbital diameter
strictly greater than $1$, witnessing a non-$2$-transitive primitive affine group in the paper's
domain with multiple nonzero linear orbits. -/
theorem one_lt_affineOrbitalDiam_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    1 < affineOrbitalDiam (signedCyclicWreathSubgroup p) :=
  Nat.lt_of_lt_of_le (by omega : 1 < 3)
    (three_le_affineOrbitalDiam_signedCyclicWreathSubgroup hp2)

/-- Concrete joint-hypothesis non-vacuity witness for `signedCyclicWreathSubgroup 3`:
$C_2 \wr C_3 \le \mathrm{GL}_3(\mathbb{F}_3)$ acts irreducibly, its affine semidirect group acts
preprimitively, $3 \mid |C_2 \wr C_3|$, and its directed orbital diameter is at least
$3(3 - 1)/2 = 3$. -/
theorem witness_signedCyclicWreathSubgroup_three :
    IsIrreducibleLinearSubgroup (signedCyclicWreathSubgroup 3) ∧
      MulAction.IsPreprimitive
        (semidirectSubgroup (signedCyclicWreathSubgroup 3)) (Fin 3 → ZMod 3) ∧
      3 ∣ Nat.card (signedCyclicWreathSubgroup 3) ∧
      3 ≤ affineOrbitalDiam (signedCyclicWreathSubgroup 3) :=
  ⟨isIrreducibleLinearSubgroup_signedCyclicWreathSubgroup (by decide),
    isPreprimitive_semidirectSubgroup_signedCyclicWreathSubgroup (by decide),
    prime_dvd_card_signedCyclicWreathSubgroup,
    three_le_affineOrbitalDiam_signedCyclicWreathSubgroup (by decide)⟩

end SignedCyclicWreathSubgroup

/-! ### 3. Canonical wreath-product isomorphism and order formula -/

section WreathProductIsomorphism

private def zmodTwoSign (p : ℕ) (x : Multiplicative (ZMod 2)) : ZMod p :=
  if Multiplicative.toAdd x = 0 then 1 else -1

private lemma zmodTwoSign_or (p : ℕ) (x : Multiplicative (ZMod 2)) :
    zmodTwoSign p x = 1 ∨ zmodTwoSign p x = -1 := by
  by_cases h : Multiplicative.toAdd x = 0 <;> simp [zmodTwoSign, h]

private lemma zmodTwoSign_sq (p : ℕ) (x : Multiplicative (ZMod 2)) :
    zmodTwoSign p x * zmodTwoSign p x = 1 := by
  by_cases h : Multiplicative.toAdd x = 0 <;> simp [zmodTwoSign, h]

private lemma zmodTwo_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma zmodTwoSign_mul (p : ℕ) (x y : Multiplicative (ZMod 2)) :
    zmodTwoSign p (x * y) = zmodTwoSign p x * zmodTwoSign p y := by
  have hxy : Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl
  rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd x) with hx | hx <;>
    rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy
  · simp [zmodTwoSign, hxy, hx, hy]
  · simp [zmodTwoSign, hxy, hx, hy]
  · simp [zmodTwoSign, hxy, hx, hy]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [zmodTwoSign, hxy, hx, hy, h11]

private lemma one_ne_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : ZMod p) ≠ -1 := fun hEq ↦
  two_ne_zero_zmod hp2 <| by
    calc
      (2 : ZMod p) = 1 + 1 := by ring
      _ = -1 + 1 := by nth_rw 1 [hEq]
      _ = 0 := neg_add_cancel 1

private def wreathToGL (p : ℕ) [Fact p.Prime]
    (w : TauCeti.PermutationWreathProduct
      (Multiplicative (ZMod 2)) (Multiplicative (Fin p)) (Multiplicative (Fin p))) :
    LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v i ↦
        zmodTwoSign p (w.left (Multiplicative.ofAdd i)) *
          v (i - Multiplicative.toAdd w.right)
      invFun := fun v i ↦
        zmodTwoSign p (w.left (Multiplicative.ofAdd (i + Multiplicative.toAdd w.right))) *
          v (i + Multiplicative.toAdd w.right)
      left_inv := fun v ↦ funext fun i ↦ by
        simp only [add_sub_cancel_right]; rw [← mul_assoc, zmodTwoSign_sq, one_mul]
      right_inv := fun v ↦ funext fun i ↦ by
        simp only [sub_add_cancel]; rw [← mul_assoc, zmodTwoSign_sq, one_mul]
      map_add' := fun x y ↦ funext fun i ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma wreathToGL_mem (p : ℕ) [Fact p.Prime]
    (w : TauCeti.PermutationWreathProduct
      (Multiplicative (ZMod 2)) (Multiplicative (Fin p)) (Multiplicative (Fin p))) :
    wreathToGL p w ∈ signedCyclicWreathSubgroup p := by
  rw [mem_signedCyclicWreathSubgroup_iff]
  refine ⟨-Multiplicative.toAdd w.right,
    fun i ↦ zmodTwoSign p (w.left (Multiplicative.ofAdd i)),
    fun i ↦ zmodTwoSign_or p _, fun v i ↦ ?_⟩
  change zmodTwoSign p (w.left (Multiplicative.ofAdd i)) *
      v (i - Multiplicative.toAdd w.right) = _
  rw [sub_eq_add_neg]

private def glToWreath {p : ℕ} [Fact p.Prime] (g : signedCyclicWreathSubgroup p) :
    TauCeti.PermutationWreathProduct
      (Multiplicative (ZMod 2)) (Multiplicative (Fin p)) (Multiplicative (Fin p)) :=
  let εg : Fin p → ZMod p := g.1 • (1 : Fin p → ZMod p)
  let idVec : Fin p → ZMod p := fun j ↦ (j.val : ZMod p)
  let sg : Fin p := ⟨(εg 0 * (g.1 • idVec) 0).val, ZMod.val_lt _⟩
  ⟨fun x ↦ Multiplicative.ofAdd (if εg (Multiplicative.toAdd x) = 1 then (0 : ZMod 2) else 1),
    Multiplicative.ofAdd (-sg)⟩

/-- Canonical multiplicative group isomorphism between the regular wreath product $C_2 \wr C_p$
(`TauCeti.PermutationWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (Fin p))
(Multiplicative (Fin p))`) and `signedCyclicWreathSubgroup p` for every odd prime $p$ (`p ≠ 2`). -/
def signedCyclicWreathSubgroupMulEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    TauCeti.PermutationWreathProduct
      (Multiplicative (ZMod 2)) (Multiplicative (Fin p)) (Multiplicative (Fin p)) ≃*
    signedCyclicWreathSubgroup p where
  toFun w := ⟨wreathToGL p w, wreathToGL_mem p w⟩
  invFun := glToWreath
  left_inv w := by
    have h1n1 : (1 : ZMod p) ≠ -1 := one_ne_neg_one_zmod hp2
    let εw : Fin p → ZMod p := fun i ↦ zmodTwoSign p (w.left (Multiplicative.ofAdd i))
    let sw : Fin p := -Multiplicative.toAdd w.right
    have hε : wreathToGL p w • (1 : Fin p → ZMod p) = εw :=
      funext fun i ↦ mul_one (zmodTwoSign p (w.left (Multiplicative.ofAdd i)))
    have hs :
        (⟨((wreathToGL p w • (1 : Fin p → ZMod p)) 0 *
            (wreathToGL p w • (fun j : Fin p ↦ (j.val : ZMod p))) 0).val,
          ZMod.val_lt _⟩ : Fin p) = sw := by
      ext
      have hprod :
          (wreathToGL p w • (1 : Fin p → ZMod p)) 0 *
            (wreathToGL p w • (fun j : Fin p ↦ (j.val : ZMod p))) 0 = (sw.val : ZMod p) := by
        rw [hε]
        change εw 0 * (εw 0 * ((0 - Multiplicative.toAdd w.right).val : ZMod p)) =
          (sw.val : ZMod p)
        rw [zero_sub, ← mul_assoc, zmodTwoSign_sq, one_mul]
      simp only [hprod, ZMod.val_natCast_of_lt sw.isLt]
    refine SemidirectProduct.ext (funext fun x ↦ ?_) ?_
    · dsimp only [glToWreath]
      rw [hε]
      apply Multiplicative.toAdd.injective
      change (if zmodTwoSign p (w.left x) = 1 then (0 : ZMod 2) else 1) =
        Multiplicative.toAdd (w.left x)
      rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd (w.left x)) with hx0 | hx1
      · simp [zmodTwoSign, hx0]
      · simp [zmodTwoSign, hx1, h1n1.symm]
    · dsimp only [glToWreath]; rw [hs]; simp [sw]
  right_inv g := by
    have h1n1 : (1 : ZMod p) ≠ -1 := one_ne_neg_one_zmod hp2
    obtain ⟨s, ε, hε_pm, hg_eq⟩ := mem_signedCyclicWreathSubgroup_iff.mp g.2
    have hεg : g.1 • (1 : Fin p → ZMod p) = ε := funext fun i ↦ by rw [hg_eq, Pi.one_apply, mul_one]
    have hsg :
        (⟨((g.1 • (1 : Fin p → ZMod p)) 0 *
            (g.1 • (fun j : Fin p ↦ (j.val : ZMod p))) 0).val,
          ZMod.val_lt _⟩ : Fin p) = s := by
      ext
      have hprod :
          (g.1 • (1 : Fin p → ZMod p)) 0 *
            (g.1 • (fun j : Fin p ↦ (j.val : ZMod p))) 0 = (s.val : ZMod p) := by
        rw [hεg, hg_eq, zero_add, ← mul_assoc]
        have hsq : ε 0 * ε 0 = 1 := by rcases hε_pm 0 with h1 | h1 <;> simp [h1]
        rw [hsq, one_mul]
      simp only [hprod, ZMod.val_natCast_of_lt s.isLt]
    refine Subtype.ext (Units.ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_))
    change zmodTwoSign p ((glToWreath g).left (Multiplicative.ofAdd i)) *
        v (i - Multiplicative.toAdd (glToWreath g).right) = (g.1 • v) i
    dsimp only [glToWreath]
    rw [hsg, hεg, toAdd_ofAdd, toAdd_ofAdd, sub_neg_eq_add, hg_eq]
    congr 1
    rcases hε_pm i with hi1 | hin1
    · simp [zmodTwoSign, hi1]
    · simp [zmodTwoSign, hin1, h1n1.symm]
  map_mul' w₁ w₂ := by
    refine Subtype.ext (Units.ext (LinearMap.ext fun v ↦ funext fun i ↦ ?_))
    change zmodTwoSign p ((w₁ * w₂).left (Multiplicative.ofAdd i)) *
        v (i - Multiplicative.toAdd (w₁ * w₂).right) =
      zmodTwoSign p (w₁.left (Multiplicative.ofAdd i)) *
        (zmodTwoSign p
          (w₂.left (Multiplicative.ofAdd (i - Multiplicative.toAdd w₁.right))) *
          v (i - Multiplicative.toAdd w₁.right - Multiplicative.toAdd w₂.right))
    have hact :
        w₁.right⁻¹ • Multiplicative.ofAdd i =
          Multiplicative.ofAdd (i - Multiplicative.toAdd w₁.right) := by
      change w₁.right⁻¹ * Multiplicative.ofAdd i = _
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, neg_add_eq_sub]
    rw [TauCeti.PermutationWreathProduct.mul_left, hact, zmodTwoSign_mul,
      SemidirectProduct.mul_right, toAdd_mul, sub_sub, mul_assoc]

/-- Coordinatewise scalar-action evaluation of `signedCyclicWreathSubgroupMulEquiv hp2 w`. -/
@[simp] theorem signedCyclicWreathSubgroupMulEquiv_smul_apply {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2)
    (w : TauCeti.PermutationWreathProduct
      (Multiplicative (ZMod 2)) (Multiplicative (Fin p)) (Multiplicative (Fin p)))
    (v : Fin p → ZMod p) (i : Fin p) :
    ((signedCyclicWreathSubgroupMulEquiv hp2 w :
        LinearMap.GeneralLinearGroup (ZMod p) (Fin p → ZMod p)) • v) i =
      (if Multiplicative.toAdd (w.left (Multiplicative.ofAdd i)) = 0 then 1 else -1) *
        v (i - Multiplicative.toAdd w.right) := by
  rfl

/-- For every odd prime $p$ (`p ≠ 2`), the order of `signedCyclicWreathSubgroup p` equals
$2^p \cdot p = |C_2 \wr C_p|$. -/
theorem card_signedCyclicWreathSubgroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (signedCyclicWreathSubgroup p) = 2 ^ p * p := by
  rw [← Nat.card_congr (signedCyclicWreathSubgroupMulEquiv hp2).toEquiv,
    TauCeti.PermutationWreathProduct.card]
  simp [Nat.card_eq_fintype_card]

end WreathProductIsomorphism

end Papers.arxiv_2305_03460

end
