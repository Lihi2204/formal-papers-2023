module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v3, https://arxiv.org/abs/2305.04173v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Truncated Power Series and Deformation Modules

This module formalizes truncated formal power series rings `k⟦X⟧ / (X ^ (n + 1))` and extended
deformation modules `DeformMod k V n = TruncSeries k n ⊗[k] V` used in the deformation theory
of braided algebras, under standard Lean axioms.

## Main declarations

* `TruncSeries k n`: the quotient ring `PowerSeries k ⧸ Ideal.span {(PowerSeries.X) ^ (n + 1)}`.
* `hbar k n`: the residue class of `PowerSeries.X` in `TruncSeries k n`, satisfying
  `(hbar k n) ^ (n + 1) = 0`.
* `coeff k n m` and `coeffEquiv k n`: coefficient extraction linear maps and linear equivalence
  `TruncSeries k n ≃ₗ[k] (Fin (n + 1) → k)`.
* `truncSeriesOneEquivDualNumber k`: ring isomorphism `TruncSeries k 1 ≃+* DualNumber k`.
* `truncProj k h` and `truncSeriesZeroEquiv k`: reduction ring homomorphisms
  `TruncSeries k n →+* TruncSeries k m` for `m ≤ n` and `TruncSeries k 0 ≃+* k`.
* `DeformMod k V n`, `deformModEquiv k V n`, and `deformModOneEquivProd`: the extended module
  `TruncSeries k n ⊗[k] V` and its componentwise identifications with `Fin (n + 1) → V` and
  `V × V`.
* `baseChangeBilinear`, `baseChangeTensorEnd`, `deformBilinearEquiv`, `deformTensorEndEquiv`,
  and `deformEndEquiv`: base-change maps and coefficient extraction equivalences for
  `TruncSeries k n`-linear maps on deformation modules.
* `deformTensorAutOfEquiv`: automatic invertibility of formal perturbations
  `R + ∑ i, hbar ^ (i + 1) • φ_i` when `R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V`.

## Source correspondence

Formalizes the truncated power series rings `k[[ℏ]] / (ℏ^{n+1})` and extended modules
`V ⊗_k k[[ℏ]] / (ℏ^{n+1})` from Sections 3 and 6 (`sec:infinitesimal_deform`, `def:inf_deform`,
`sec:quadratic_deform`, `def:higher_deform`) of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v3`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section TruncSeries

/-- The truncated formal power series ring `k⟦X⟧ / (X ^ (n + 1))` over a commutative ring `k`. -/
def TruncSeries (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}

noncomputable instance instCommRingTruncSeries (k : Type*) [CommRing k] (n : ℕ) :
    CommRing (TruncSeries k n) :=
  inferInstanceAs (CommRing
    (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))

noncomputable instance instAlgebraTruncSeries (k : Type*) [CommRing k] (n : ℕ) :
    Algebra k (TruncSeries k n) :=
  inferInstanceAs (Algebra k
    (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))

/-- The canonical quotient `k`-algebra homomorphism `PowerSeries k →ₐ[k] TruncSeries k n`. -/
noncomputable def mkTruncSeries (k : Type*) [CommRing k] (n : ℕ) :
    PowerSeries k →ₐ[k] TruncSeries k n where
  toRingHom := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)})
  commutes' _ := rfl

@[elab_as_elim]
private theorem truncSeries_induction_on {k : Type*} [CommRing k] {n : ℕ}
    {motive : TruncSeries k n → Prop} (x : TruncSeries k n)
    (h : ∀ f : PowerSeries k, motive (mkTruncSeries k n f)) : motive x :=
  Quotient.inductionOn' x h

/-- Universal property of `TruncSeries k n`: lift a ring homomorphism `PowerSeries k →+* S`
vanishing on `Ideal.span {X ^ (n + 1)}` to `TruncSeries k n →+* S`. -/
noncomputable def liftTruncSeries {k : Type*} [CommRing k] (n : ℕ)
    {S : Type*} [CommRing S] (f : PowerSeries k →+* S)
    (hf : ∀ g ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}, f g = 0) :
    TruncSeries k n →+* S :=
  Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) f hf

@[simp]
theorem liftTruncSeries_mk {k : Type*} [CommRing k] {n : ℕ}
    {S : Type*} [CommRing S] (f : PowerSeries k →+* S)
    (hf : ∀ g ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}, f g = 0)
    (g : PowerSeries k) :
    liftTruncSeries n f hf (mkTruncSeries k n g) = f g :=
  rfl

/-- The nilpotent generator `ℏ` of `TruncSeries k n`, defined as the residue class of `X`. -/
noncomputable def hbar (k : Type*) [CommRing k] (n : ℕ) : TruncSeries k n :=
  mkTruncSeries k n PowerSeries.X

/-- The generator `hbar k n` satisfies `(hbar k n) ^ (n + 1) = 0`. -/
@[simp]
theorem hbar_pow_succ {k : Type*} [CommRing k] {n : ℕ} :
    (hbar k n) ^ (n + 1) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)})
    ((PowerSeries.X : PowerSeries k) ^ (n + 1)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Any power of `hbar k n` of exponent at least `n + 1` vanishes. -/
theorem hbar_pow_of_le {k : Type*} [CommRing k] {n m : ℕ} (h : n + 1 ≤ m) :
    (hbar k n) ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [pow_add, hbar_pow_succ, mul_zero]

private theorem coeff_mem_span_X_pow_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (m : Fin (n + 1)) {f : PowerSeries k}
    (hf : f ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) :
    PowerSeries.coeff m.1 f = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hf
  exact hf m.1 m.isLt

/-- Extraction of the `m`-th coefficient (`m < n + 1`) of a truncated power series. -/
noncomputable def coeff (k : Type*) [CommRing k] (n : ℕ) (m : Fin (n + 1)) :
    TruncSeries k n →ₗ[k] k where
  toFun x := Quotient.liftOn' x (PowerSeries.coeff m.1) fun f g h ↦ by
    rw [Submodule.quotientRel_def] at h
    rw [← sub_eq_zero, ← map_sub]
    exact coeff_mem_span_X_pow_eq_zero m h
  map_add' x y := Quotient.inductionOn₂' x y fun f g ↦ map_add _ f g
  map_smul' c x := by
    induction x using truncSeries_induction_on with | h f =>
    rw [← map_smul (mkTruncSeries k n)]
    exact map_smul (PowerSeries.coeff m.1) c f

@[simp]
theorem coeff_mk {k : Type*} [CommRing k] {n : ℕ} (m : Fin (n + 1)) (f : PowerSeries k) :
    coeff k n m (mkTruncSeries k n f) = PowerSeries.coeff m.1 f :=
  rfl

@[simp]
theorem coeff_one {k : Type*} [CommRing k] {n : ℕ} (m : Fin (n + 1)) :
    coeff k n m 1 = if (m : ℕ) = 0 then 1 else 0 := by
  rw [← map_one (mkTruncSeries k n), coeff_mk, PowerSeries.coeff_one]

@[simp]
theorem coeff_algebraMap {k : Type*} [CommRing k] {n : ℕ} (m : Fin (n + 1)) (r : k) :
    coeff k n m (algebraMap k (TruncSeries k n) r) = if (m : ℕ) = 0 then r else 0 := by
  change PowerSeries.coeff m.1 (PowerSeries.C r) = _
  exact PowerSeries.coeff_C m.1 r

@[simp]
theorem coeff_hbar {k : Type*} [CommRing k] {n : ℕ} (m : Fin (n + 1)) :
    coeff k n m (hbar k n) = if (m : ℕ) = 1 then 1 else 0 := by
  rw [hbar, coeff_mk, PowerSeries.coeff_X]

@[simp]
theorem coeff_hbar_pow {k : Type*} [CommRing k] {n : ℕ} (i : ℕ) (m : Fin (n + 1)) :
    coeff k n m ((hbar k n) ^ i) = if (m : ℕ) = i then 1 else 0 := by
  rw [hbar, ← map_pow, coeff_mk, PowerSeries.coeff_X_pow]

@[simp]
theorem coeff_mul {k : Type*} [CommRing k] {n : ℕ} (m : Fin (n + 1))
    (x y : TruncSeries k n) :
    coeff k n m (x * y) = ∑ i : Fin (m.1 + 1),
      coeff k n ⟨i.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) m.2⟩ x *
      coeff k n ⟨m.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ y := by
  induction x using truncSeries_induction_on with | h f =>
  induction y using truncSeries_induction_on with | h g =>
  rw [← map_mul, coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b g) m.1,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Two truncated power series are equal if and only if all their coefficients agree. -/
@[ext]
theorem truncSeries_ext {k : Type*} [CommRing k] {n : ℕ} {x y : TruncSeries k n}
    (h : ∀ m : Fin (n + 1), coeff k n m x = coeff k n m y) : x = y := by
  induction x using truncSeries_induction_on with | h f =>
  induction y using truncSeries_induction_on with | h g =>
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) f =
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}) g
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  exact h ⟨m, hm⟩

/-- Linear equivalence between `TruncSeries k n` and coefficient tuples `Fin (n + 1) → k`. -/
noncomputable def coeffEquiv (k : Type*) [CommRing k] (n : ℕ) :
    TruncSeries k n ≃ₗ[k] (Fin (n + 1) → k) where
  toFun x m := coeff k n m x
  map_add' x y := by ext m; simp
  map_smul' c x := by ext m; simp
  invFun f := ∑ i : Fin (n + 1), f i • (hbar k n) ^ (i : ℕ)
  left_inv x := by
    rw [Papers.arxiv_2305_04173.truncSeries_ext_iff]
    intro m
    simp [Fin.val_inj]
  right_inv f := by
    ext m
    simp [Fin.val_inj]

attribute [simp] Papers.arxiv_2305_04173.truncSeries_ext_iff

@[simp]
theorem coeffEquiv_apply {k : Type*} [CommRing k] {n : ℕ}
    (x : TruncSeries k n) (m : Fin (n + 1)) :
    coeffEquiv k n x m = coeff k n m x :=
  rfl

@[simp]
theorem coeffEquiv_symm_apply {k : Type*} [CommRing k] {n : ℕ} (f : Fin (n + 1) → k) :
    (coeffEquiv k n).symm f = ∑ i : Fin (n + 1), f i • (hbar k n) ^ (i : ℕ) :=
  rfl

/-- Expansion of any truncated power series in powers of `hbar k n`. -/
theorem truncSeries_eq_sum {k : Type*} [CommRing k] {n : ℕ} (x : TruncSeries k n) :
    x = ∑ i : Fin (n + 1), coeff k n i x • (hbar k n) ^ (i : ℕ) :=
  ((coeffEquiv k n).symm_apply_apply x).symm

/-- Ring homomorphism `PowerSeries k →+* DualNumber k` extracting the first two coefficients. -/
noncomputable def toDualNumberRingHom (k : Type*) [CommRing k] :
    PowerSeries k →+* DualNumber k where
  toFun f := TrivSqZeroExt.inl (PowerSeries.constantCoeff f) +
    TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_zero' := by simp
  map_one' := by
    ext <;> simp [PowerSeries.coeff_one]
  map_add' f g := by
    ext <;> simp
  map_mul' f g := by
    ext
    · simp [PowerSeries.coeff_mul]
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

theorem toDualNumberRingHom_mem_span {k : Type*} [CommRing k] {f : PowerSeries k}
    (hf : f ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (1 + 1)}) :
    toDualNumberRingHom k f = 0 := by
  have h0 : PowerSeries.constantCoeff f = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_mem_span_X_pow_eq_zero (0 : Fin 2) hf
  have h1 : PowerSeries.coeff 1 f = 0 := coeff_mem_span_X_pow_eq_zero (1 : Fin 2) hf
  simp [toDualNumberRingHom, h0, h1]

/-- Ring isomorphism between first-order truncated power series `TruncSeries k 1` and
`DualNumber k`. -/
noncomputable def truncSeriesOneEquivDualNumber (k : Type*) [CommRing k] :
    TruncSeries k 1 ≃+* DualNumber k where
  toFun := liftTruncSeries 1 (toDualNumberRingHom k) fun _ ↦ toDualNumberRingHom_mem_span
  invFun z := algebraMap k (TruncSeries k 1) z.fst + z.snd • hbar k 1
  left_inv x := by
    induction x using truncSeries_induction_on with | h f =>
    ext m
    fin_cases m <;> simp [toDualNumberRingHom]
  right_inv z := by
    have h1 : algebraMap k (TruncSeries k 1) z.fst =
        mkTruncSeries k 1 (algebraMap k (PowerSeries k) z.fst) :=
      ((mkTruncSeries k 1).commutes z.fst).symm
    have h2 : z.snd • hbar k 1 = mkTruncSeries k 1 (z.snd • PowerSeries.X) := by
      rw [hbar, ← map_smul]
    change liftTruncSeries 1 (toDualNumberRingHom k)
      (fun _ ↦ toDualNumberRingHom_mem_span)
      (algebraMap k (TruncSeries k 1) z.fst + z.snd • hbar k 1) = z
    rw [h1, h2, ← map_add, liftTruncSeries_mk]
    ext <;> simp [toDualNumberRingHom]
  map_mul' x y :=
    map_mul (liftTruncSeries 1 (toDualNumberRingHom k) fun _ ↦ toDualNumberRingHom_mem_span) x y
  map_add' x y :=
    map_add (liftTruncSeries 1 (toDualNumberRingHom k) fun _ ↦ toDualNumberRingHom_mem_span) x y

@[simp]
theorem truncSeriesOneEquivDualNumber_apply_fst {k : Type*} [CommRing k]
    (x : TruncSeries k 1) :
    (truncSeriesOneEquivDualNumber k x).fst = coeff k 1 0 x := by
  induction x using truncSeries_induction_on with | h f =>
  change (liftTruncSeries 1 (toDualNumberRingHom k)
    (fun _ ↦ toDualNumberRingHom_mem_span) (mkTruncSeries k 1 f)).fst = _
  rw [liftTruncSeries_mk]
  simp [toDualNumberRingHom]

@[simp]
theorem truncSeriesOneEquivDualNumber_apply_snd {k : Type*} [CommRing k]
    (x : TruncSeries k 1) :
    (truncSeriesOneEquivDualNumber k x).snd = coeff k 1 1 x := by
  induction x using truncSeries_induction_on with | h f =>
  change (liftTruncSeries 1 (toDualNumberRingHom k)
    (fun _ ↦ toDualNumberRingHom_mem_span) (mkTruncSeries k 1 f)).snd = _
  rw [liftTruncSeries_mk]
  simp [toDualNumberRingHom]

@[simp]
theorem truncSeriesOneEquivDualNumber_hbar {k : Type*} [CommRing k] :
    truncSeriesOneEquivDualNumber k (hbar k 1) = DualNumber.eps := by
  ext <;> simp

@[simp]
theorem truncSeriesOneEquivDualNumber_symm_apply {k : Type*} [CommRing k]
    (z : DualNumber k) :
    (truncSeriesOneEquivDualNumber k).symm z =
      algebraMap k (TruncSeries k 1) z.fst + z.snd • hbar k 1 :=
  rfl

theorem truncSeriesOneEquivDualNumber_symm_eps {k : Type*} [CommRing k] :
    (truncSeriesOneEquivDualNumber k).symm DualNumber.eps = hbar k 1 := by
  rw [truncSeriesOneEquivDualNumber_symm_apply]
  simp

/-- Canonical projection ring homomorphism `TruncSeries k n →+* TruncSeries k m` for `m ≤ n`. -/
noncomputable def truncProj (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n) :
    TruncSeries k n →+* TruncSeries k m :=
  Ideal.Quotient.factor <|
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.add_le_add_right h 1))

/-- Canonical projection `k`-algebra homomorphism `TruncSeries k n →ₐ[k] TruncSeries k m`
for `m ≤ n`. -/
noncomputable def truncProjAlgHom (k : Type*) [CommRing k] {m n : ℕ} (h : m ≤ n) :
    TruncSeries k n →ₐ[k] TruncSeries k m where
  __ := truncProj k h
  commutes' _ := rfl

@[simp]
theorem truncProj_mk {k : Type*} [CommRing k] {m n : ℕ} (h : m ≤ n) (f : PowerSeries k) :
    truncProj k h (mkTruncSeries k n f) = mkTruncSeries k m f :=
  rfl

@[simp]
theorem truncProj_hbar {k : Type*} [CommRing k] {m n : ℕ} (h : m ≤ n) :
    truncProj k h (hbar k n) = hbar k m :=
  rfl

@[simp]
theorem truncProj_algebraMap {k : Type*} [CommRing k] {m n : ℕ} (h : m ≤ n) (r : k) :
    truncProj k h (algebraMap k (TruncSeries k n) r) = algebraMap k (TruncSeries k m) r :=
  rfl

@[simp]
theorem truncProj_refl {k : Type*} [CommRing k] (n : ℕ) :
    truncProj k (le_refl n) = RingHom.id (TruncSeries k n) := by
  ext x
  induction x using truncSeries_induction_on with | h f =>
  rfl

theorem truncProj_comp {k : Type*} [CommRing k] {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (truncProj k h₁).comp (truncProj k h₂) = truncProj k (h₁.trans h₂) := by
  ext x
  induction x using truncSeries_induction_on with | h f =>
  rfl

@[simp]
theorem coeff_truncProj {k : Type*} [CommRing k] {m n : ℕ} (h : m ≤ n)
    (i : Fin (m + 1)) (x : TruncSeries k n) :
    coeff k m i (truncProj k h x) =
      coeff k n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right h 1)⟩ x := by
  induction x using truncSeries_induction_on with | h f =>
  simp

theorem truncProj_surjective {k : Type*} [CommRing k] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (truncProj k h) :=
  Ideal.Quotient.factor_surjective _

/-- Ring isomorphism `TruncSeries k 0 ≃+* k` given by extracting the constant term. -/
noncomputable def truncSeriesZeroEquiv (k : Type*) [CommRing k] : TruncSeries k 0 ≃+* k where
  toFun := coeff k 0 0
  invFun := algebraMap k (TruncSeries k 0)
  left_inv x := by
    ext m
    fin_cases m
    simp
  right_inv r := by simp
  map_mul' x y := by
    simp
  map_add' x y := map_add _ x y

@[simp]
theorem truncSeriesZeroEquiv_apply {k : Type*} [CommRing k] (x : TruncSeries k 0) :
    truncSeriesZeroEquiv k x = coeff k 0 0 x :=
  rfl

@[simp]
theorem truncSeriesZeroEquiv_symm_apply {k : Type*} [CommRing k] (r : k) :
    (truncSeriesZeroEquiv k).symm r = algebraMap k (TruncSeries k 0) r :=
  rfl

theorem truncSeriesZeroEquiv_truncProj {k : Type*} [CommRing k] (n : ℕ)
    (x : TruncSeries k n) :
    truncSeriesZeroEquiv k (truncProj k (Nat.zero_le n) x) = coeff k n 0 x := by
  simp

end TruncSeries

section DeformMod

/-- The deformed `TruncSeries k n`-module `TruncSeries k n ⊗[k] V` extending a `k`-module `V`. -/
abbrev DeformMod (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :=
  TruncSeries k n ⊗[k] V

/-- Linear equivalence `(Fin m → k) ⊗[k] V ≃ₗ[k] (Fin m → V)`. -/
noncomputable def piScalarLeftEquiv
    (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (m : ℕ) :
    (Fin m → k) ⊗[k] V ≃ₗ[k] (Fin m → V) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift {
      toFun f := {
        toFun v j := f j • v
        map_add' v₁ v₂ := by ext j; simp
        map_smul' c v := by
          ext j
          dsimp
          rw [smul_comm] }
      map_add' f₁ f₂ := by ext v j; simp [add_smul]
      map_smul' c f := by
        ext v j
        dsimp
        rw [mul_smul] })
    (LinearMap.lsum k (fun _ : Fin m ↦ V) k fun j ↦
      (TensorProduct.mk k (Fin m → k) V) (Pi.single j 1))
    (by
      ext j v i
      simp [Pi.single_apply, ite_smul])
    (by
      refine LinearMap.ext fun x ↦ ?_
      induction x with
      | tmul f v =>
        simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.lift.tmul,
          LinearMap.lsum_apply, LinearMap.coe_sum, LinearMap.proj_apply, Finset.sum_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        have hsum : (∑ i : Fin m, (TensorProduct.mk k (Fin m → k) V) (Pi.single i 1) (f i • v)) =
            (∑ i : Fin m, f i • Pi.single i (1 : k)) ⊗ₜ[k] v := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.mk_apply, TensorProduct.smul_tmul]
        rw [hsum]
        congr 1
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      | add x y hx hy => simp only [map_add, hx, hy])

/-- Linear equivalence between `DeformMod k V n` and `Fin (n + 1) → V`. -/
noncomputable def deformModEquiv
    (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    DeformMod k V n ≃ₗ[k] (Fin (n + 1) → V) :=
  (LinearEquiv.rTensor V (coeffEquiv k n)).trans (piScalarLeftEquiv k V (n + 1))

@[simp]
theorem deformModEquiv_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (r : TruncSeries k n) (v : V) :
    deformModEquiv k V n (r ⊗ₜ[k] v) = fun j ↦ coeff k n j r • v :=
  rfl

theorem deformModEquiv_hbar_pow_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i : Fin (n + 1)) (v : V) :
    deformModEquiv k V n (((hbar k n) ^ (i : ℕ)) ⊗ₜ[k] v) = Pi.single i v := by
  ext j
  simp [Pi.single_apply, ← Fin.val_inj, eq_comm]

theorem deformModEquiv_hbar_pow_nat_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (i : ℕ) (v : V) :
    deformModEquiv k V n (((hbar k n) ^ i) ⊗ₜ[k] v) =
      fun j : Fin (n + 1) ↦ if (j : ℕ) = i then v else 0 := by
  ext j
  simp

@[simp]
theorem deformModEquiv_symm_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g : Fin (n + 1) → V) :
    (deformModEquiv k V n).symm g =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) ⊗ₜ[k] g i := by
  apply (deformModEquiv k V n).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  simp only [deformModEquiv_hbar_pow_tmul, Finset.univ_sum_single]

/-- Two elements of `DeformMod k V n` are equal if their `deformModEquiv` components agree. -/
theorem deformMod_ext
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {x y : DeformMod k V n}
    (h : ∀ j : Fin (n + 1), deformModEquiv k V n x j = deformModEquiv k V n y j) :
    x = y :=
  (deformModEquiv k V n).injective (funext h)

/-- Expansion of any element of `DeformMod k V n` into powers of `hbar k n`. -/
theorem deformMod_eq_sum
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (x : DeformMod k V n) :
    x = ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) ⊗ₜ[k] deformModEquiv k V n x i := by
  simpa only [deformModEquiv_symm_apply] using ((deformModEquiv k V n).symm_apply_apply x).symm

/-- Linear equivalence between `DeformMod k V 1` and `V × V`. -/
noncomputable def deformModOneEquivProd
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] :
    DeformMod k V 1 ≃ₗ[k] V × V :=
  (deformModEquiv k V 1).trans {
    toFun g := (g 0, g 1)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun p := ![p.1, p.2]
    left_inv g := by
      ext i
      fin_cases i <;> rfl
    right_inv p := rfl }

@[simp]
theorem deformModOneEquivProd_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (r : TruncSeries k 1) (v : V) :
    deformModOneEquivProd (r ⊗ₜ[k] v) = (coeff k 1 0 r • v, coeff k 1 1 r • v) :=
  rfl

@[simp]
theorem deformModOneEquivProd_symm_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (p : V × V) :
    (deformModOneEquivProd : DeformMod k V 1 ≃ₗ[k] V × V).symm p =
      (1 : TruncSeries k 1) ⊗ₜ[k] p.1 + hbar k 1 ⊗ₜ[k] p.2 := by
  simp [deformModOneEquivProd, Fin.sum_univ_two]
  rfl

end DeformMod

section BaseChange

/-- Coefficient extraction for `TruncSeries k n`-linear maps between extended modules
`TruncSeries k n ⊗[k] U` and `TruncSeries k n ⊗[k] W`. -/
noncomputable def deformHomEquiv
    {k U W : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (n : ℕ) :
    (TruncSeries k n ⊗[k] U →ₗ[TruncSeries k n] TruncSeries k n ⊗[k] W) ≃ₗ[k]
      (Fin (n + 1) → (U →ₗ[k] W)) where
  toFun F i := {
    toFun u := deformModEquiv k W n (F ((1 : TruncSeries k n) ⊗ₜ[k] u)) i
    map_add' u₁ u₂ := by
      rw [TensorProduct.tmul_add, map_add, map_add, Pi.add_apply]
    map_smul' c u := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (TruncSeries k n) c,
        map_smul, IsScalarTower.algebraMap_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
  map_add' F₁ F₂ := by ext i u; simp
  map_smul' c F := by ext i u; simp
  invFun φ := ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • (φ i).baseChange (TruncSeries k n)
  left_inv F := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r u
    have hr : r ⊗ₜ[k] u = r • ((1 : TruncSeries k n) ⊗ₜ[k] u) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]
    congr 1
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      LinearMap.baseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
    exact (deformMod_eq_sum (F ((1 : TruncSeries k n) ⊗ₜ[k] u))).symm
  right_inv φ := by
    ext i u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, map_sum, deformModEquiv_hbar_pow_tmul]
    rw [← Finset.sum_apply, Finset.univ_sum_single]

@[simp]
theorem deformHomEquiv_apply_apply
    {k U W : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {n : ℕ}
    (F : TruncSeries k n ⊗[k] U →ₗ[TruncSeries k n] TruncSeries k n ⊗[k] W)
    (i : Fin (n + 1)) (u : U) :
    deformHomEquiv n F i u = deformModEquiv k W n (F ((1 : TruncSeries k n) ⊗ₜ[k] u)) i :=
  rfl

@[simp]
theorem deformHomEquiv_symm_apply
    {k U W : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {n : ℕ}
    (φ : Fin (n + 1) → (U →ₗ[k] W)) :
    (deformHomEquiv n).symm φ =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • (φ i).baseChange (TruncSeries k n) :=
  rfl

@[simp]
theorem deformHomEquiv_baseChange
    {k U W : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {n : ℕ}
    (f : U →ₗ[k] W) (i : Fin (n + 1)) :
    deformHomEquiv n (f.baseChange (TruncSeries k n)) i = if (i : ℕ) = 0 then f else 0 := by
  ext u
  simp only [deformHomEquiv_apply_apply, LinearMap.baseChange_tmul, deformModEquiv_tmul, coeff_one]
  split_ifs <;> simp

/-- Base change of a `k`-bilinear map `V ⊗[k] V →ₗ[k] V` to `DeformMod k V n`. -/
noncomputable def baseChangeBilinear
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f : V ⊗[k] V →ₗ[k] V) :
    DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n] DeformMod k V n :=
  (f.baseChange (TruncSeries k n)).comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V).symm.toLinearMap

@[simp]
theorem baseChangeBilinear_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f : V ⊗[k] V →ₗ[k] V) (a b : TruncSeries k n) (u v : V) :
    baseChangeBilinear f ((a ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] (b ⊗ₜ[k] v)) =
      (a * b) ⊗ₜ[k] f (u ⊗ₜ[k] v) := by
  simp [baseChangeBilinear]

@[simp]
theorem baseChangeBilinear_zero
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} :
    (baseChangeBilinear (0 : V ⊗[k] V →ₗ[k] V) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) = 0 := by
  simp [baseChangeBilinear]

@[simp]
theorem baseChangeBilinear_add
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f g : V ⊗[k] V →ₗ[k] V) :
    (baseChangeBilinear (f + g) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) =
      baseChangeBilinear f + baseChangeBilinear g := by
  simp [baseChangeBilinear, LinearMap.add_comp]

@[simp]
theorem baseChangeBilinear_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (c : k) (f : V ⊗[k] V →ₗ[k] V) :
    (baseChangeBilinear (c • f) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) =
      c • baseChangeBilinear f := by
  simp [baseChangeBilinear, LinearMap.smul_comp]

/-- Base change of an endomorphism `V ⊗[k] V →ₗ[k] V ⊗[k] V` to
`DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n`. -/
noncomputable def baseChangeTensorEnd
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V).toLinearMap.comp
    ((g.baseChange (TruncSeries k n)).comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange
        k (TruncSeries k n) V V).symm.toLinearMap)

@[simp]
theorem baseChangeTensorEnd_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) (a b : TruncSeries k n) (u v : V) :
    baseChangeTensorEnd g ((a ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n] (b ⊗ₜ[k] v)) =
      TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V
        ((a * b) ⊗ₜ[k] g (u ⊗ₜ[k] v)) := by
  simp [baseChangeTensorEnd]

@[simp]
theorem baseChangeTensorEnd_id
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} :
    (baseChangeTensorEnd (LinearMap.id : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) = LinearMap.id := by
  simp [baseChangeTensorEnd]

theorem baseChangeTensorEnd_comp
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g₁ g₂ : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (baseChangeTensorEnd (g₁ ∘ₗ g₂) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) =
      baseChangeTensorEnd g₁ ∘ₗ baseChangeTensorEnd g₂ := by
  refine LinearMap.ext fun x ↦ ?_
  simp [baseChangeTensorEnd, LinearMap.baseChange_comp]

theorem baseChangeBilinear_comp_baseChangeTensorEnd
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f : V ⊗[k] V →ₗ[k] V) (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (baseChangeBilinear f :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) ∘ₗ
      baseChangeTensorEnd g = baseChangeBilinear (f ∘ₗ g) := by
  refine LinearMap.ext fun x ↦ ?_
  simp [baseChangeBilinear, baseChangeTensorEnd, LinearMap.baseChange_comp]

@[simp]
theorem baseChangeTensorEnd_zero
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} :
    (baseChangeTensorEnd (0 : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) = 0 := by
  simp [baseChangeTensorEnd]

@[simp]
theorem baseChangeTensorEnd_add
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g₁ g₂ : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (baseChangeTensorEnd (g₁ + g₂) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) =
      baseChangeTensorEnd g₁ + baseChangeTensorEnd g₂ := by
  simp [baseChangeTensorEnd, LinearMap.add_comp, LinearMap.comp_add]

@[simp]
theorem baseChangeTensorEnd_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (c : k) (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (baseChangeTensorEnd (c • g) :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) =
      c • baseChangeTensorEnd g := by
  simp [baseChangeTensorEnd, LinearMap.smul_comp, LinearMap.comp_smul]

/-- Coefficient extraction equivalence for `TruncSeries k n`-bilinear maps on `DeformMod k V n`. -/
noncomputable def deformBilinearEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} :
    (DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n] DeformMod k V n) ≃ₗ[k]
      (Fin (n + 1) → (V ⊗[k] V →ₗ[k] V)) :=
  ((LinearEquiv.congrLeft (DeformMod k V n) (TruncSeries k n)
    (TensorProduct.AlgebraTensorModule.distribBaseChange
      k (TruncSeries k n) V V)).symm.restrictScalars k).trans
    (deformHomEquiv n)

@[simp]
theorem deformBilinearEquiv_apply_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (F : DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n] DeformMod k V n)
    (i : Fin (n + 1)) (u v : V) :
    deformBilinearEquiv F i (u ⊗ₜ[k] v) =
      deformModEquiv k V n
        (F (((1 : TruncSeries k n) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n]
          ((1 : TruncSeries k n) ⊗ₜ[k] v))) i :=
  rfl

@[simp]
theorem deformBilinearEquiv_symm_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (ψ : Fin (n + 1) → (V ⊗[k] V →ₗ[k] V)) :
    (deformBilinearEquiv :
      (DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) ≃ₗ[k] (Fin (n + 1) → (V ⊗[k] V →ₗ[k] V))).symm ψ =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • baseChangeBilinear (ψ i) := by
  ext x
  simp [deformBilinearEquiv, baseChangeBilinear]

@[simp]
theorem deformBilinearEquiv_baseChangeBilinear
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f : V ⊗[k] V →ₗ[k] V) (i : Fin (n + 1)) :
    deformBilinearEquiv (baseChangeBilinear f :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n) i =
      if (i : ℕ) = 0 then f else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul u v =>
    simp only [deformBilinearEquiv_apply_tmul, baseChangeBilinear_tmul, one_mul,
      deformModEquiv_tmul, coeff_one]
    split_ifs <;> simp

@[simp]
theorem deformBilinearEquiv_hbar_pow_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (j : ℕ) (f : V ⊗[k] V →ₗ[k] V) (i : Fin (n + 1)) :
    deformBilinearEquiv (((hbar k n) ^ j) • (baseChangeBilinear f :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n)) i =
      if (i : ℕ) = j then f else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul u v =>
    simp only [deformBilinearEquiv_apply_tmul, LinearMap.smul_apply, baseChangeBilinear_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, deformModEquiv_tmul, coeff_hbar_pow]
    split_ifs <;> simp

@[simp]
theorem deformBilinearEquiv_hbar_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f : V ⊗[k] V →ₗ[k] V) (i : Fin (n + 1)) :
    deformBilinearEquiv (hbar k n • (baseChangeBilinear f :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n)) i =
      if (i : ℕ) = 1 then f else 0 := by
  simpa using deformBilinearEquiv_hbar_pow_smul 1 f i

/-- Coefficient extraction equivalence for `TruncSeries k n`-linear endomorphisms of
`DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n`. -/
noncomputable def deformTensorEndEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ} :
    (DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) ≃ₗ[k]
      (Fin (n + 1) → (V ⊗[k] V →ₗ[k] V ⊗[k] V)) :=
  ((LinearEquiv.arrowCongr
    (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V)
    (TensorProduct.AlgebraTensorModule.distribBaseChange
      k (TruncSeries k n) V V)).symm.restrictScalars k).trans
    (deformHomEquiv n)

@[simp]
theorem deformTensorEndEquiv_apply_tmul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (Φ : DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n)
    (i : Fin (n + 1)) (u v : V) :
    deformTensorEndEquiv Φ i (u ⊗ₜ[k] v) =
      deformModEquiv k (V ⊗[k] V) n
        ((TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V).symm
          (Φ (((1 : TruncSeries k n) ⊗ₜ[k] u) ⊗ₜ[TruncSeries k n]
            ((1 : TruncSeries k n) ⊗ₜ[k] v)))) i :=
  rfl

@[simp]
theorem deformTensorEndEquiv_symm_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (φ : Fin (n + 1) → (V ⊗[k] V →ₗ[k] V ⊗[k] V)) :
    (deformTensorEndEquiv :
      (DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) ≃ₗ[k]
        (Fin (n + 1) → (V ⊗[k] V →ₗ[k] V ⊗[k] V))).symm φ =
      ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) • baseChangeTensorEnd (φ i) := by
  ext x
  simp [deformTensorEndEquiv, baseChangeTensorEnd]

@[simp]
theorem deformTensorEndEquiv_baseChangeTensorEnd
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) (i : Fin (n + 1)) :
    deformTensorEndEquiv (baseChangeTensorEnd g :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) i =
      if (i : ℕ) = 0 then g else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul u v =>
    simp only [deformTensorEndEquiv_apply_tmul, baseChangeTensorEnd_tmul, one_mul,
      LinearEquiv.symm_apply_apply, deformModEquiv_tmul, coeff_one]
    split_ifs <;> simp

@[simp]
theorem deformTensorEndEquiv_hbar_pow_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (j : ℕ) (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) (i : Fin (n + 1)) :
    deformTensorEndEquiv (((hbar k n) ^ j) • (baseChangeTensorEnd g :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n)) i =
      if (i : ℕ) = j then g else 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul u v =>
    simp only [deformTensorEndEquiv_apply_tmul, LinearMap.smul_apply, baseChangeTensorEnd_tmul,
      map_smul, LinearEquiv.symm_apply_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, deformModEquiv_tmul, coeff_hbar_pow]
    split_ifs <;> simp

@[simp]
theorem deformTensorEndEquiv_hbar_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (g : V ⊗[k] V →ₗ[k] V ⊗[k] V) (i : Fin (n + 1)) :
    deformTensorEndEquiv (hbar k n • (baseChangeTensorEnd g :
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
        DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n)) i =
      if (i : ℕ) = 1 then g else 0 := by
  simpa using deformTensorEndEquiv_hbar_pow_smul 1 g i

/-- Coefficient extraction equivalence for first-order `TruncSeries k 1`-linear endomorphisms
of `DeformMod k V 1`. -/
noncomputable def deformEndEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] :
    (DeformMod k V 1 →ₗ[TruncSeries k 1] DeformMod k V 1) ≃ₗ[k] (Fin 2 → (V →ₗ[k] V)) :=
  deformHomEquiv 1

@[simp]
theorem deformEndEquiv_apply_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (f : DeformMod k V 1 →ₗ[TruncSeries k 1] DeformMod k V 1) (i : Fin 2) (v : V) :
    deformEndEquiv f i v = deformModEquiv k V 1 (f ((1 : TruncSeries k 1) ⊗ₜ[k] v)) i :=
  rfl

@[simp]
theorem deformEndEquiv_symm_apply
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (f : Fin 2 → (V →ₗ[k] V)) :
    (deformEndEquiv :
      (DeformMod k V 1 →ₗ[TruncSeries k 1] DeformMod k V 1) ≃ₗ[k]
        (Fin 2 → (V →ₗ[k] V))).symm f =
      ∑ i : Fin 2, ((hbar k 1) ^ (i : ℕ)) • (f i).baseChange (TruncSeries k 1) :=
  rfl

@[simp]
theorem deformEndEquiv_baseChange
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (f : V →ₗ[k] V) (i : Fin 2) :
    deformEndEquiv (f.baseChange (TruncSeries k 1)) i = if (i : ℕ) = 0 then f else 0 :=
  deformHomEquiv_baseChange f i

@[simp]
theorem deformEndEquiv_hbar_smul
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (f : V →ₗ[k] V) (i : Fin 2) :
    deformEndEquiv (hbar k 1 • f.baseChange (TruncSeries k 1)) i =
      if (i : ℕ) = 1 then f else 0 := by
  ext v
  simp only [deformEndEquiv_apply_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, deformModEquiv_tmul, coeff_hbar]
  split_ifs <;> simp

end BaseChange

section Invertibility

private theorem pow_hbar_smul_eq {k M : Type*} [CommRing k] [AddCommGroup M]
    (n : ℕ) [Module (TruncSeries k n) M] (C : M →ₗ[TruncSeries k n] M) :
    ∀ m : ℕ, (hbar k n • C) ^ m = (hbar k n) ^ m • C ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, pow_hbar_smul_eq n C m]
    ext x
    change hbar k n ^ m • (C ^ m) (hbar k n • C x) = (hbar k n ^ m * hbar k n) • (C ^ m) (C x)
    rw [map_smul, smul_smul]

private theorem geom_sum_neg_mul_one_add {E : Type*} [Ring E] {Y : E} {n : ℕ}
    (hY : Y ^ (n + 1) = 0) :
    (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) * (1 + Y) = 1 := by
  have h1 : (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) * (1 + Y) =
      (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) -
        ∑ m ∈ Finset.range (n + 1), (-Y) ^ (m + 1) := by
    rw [mul_add, mul_one, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ, mul_neg, neg_neg]
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
  have hpow : (-Y) ^ (n + 1) = 0 := by rw [neg_pow, hY, mul_zero]
  rw [hpow, add_zero]
  abel

private theorem one_add_mul_geom_sum_neg {E : Type*} [Ring E] {Y : E} {n : ℕ}
    (hY : Y ^ (n + 1) = 0) :
    (1 + Y) * (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) = 1 := by
  have h1 : (1 + Y) * (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) =
      (∑ m ∈ Finset.range (n + 1), (-Y) ^ m) -
        ∑ m ∈ Finset.range (n + 1), (-Y) ^ (m + 1) := by
    rw [add_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ', neg_mul, neg_neg]
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
  have hpow : (-Y) ^ (n + 1) = 0 := by rw [neg_pow, hY, mul_zero]
  rw [hpow, add_zero]
  abel

/-- General nilpotent perturbation equivalence: if `u : M ≃ₗ[TruncSeries k n] M` is an
automorphism of a `TruncSeries k n`-module `M`, then adding any `TruncSeries k n`-linear
combination `∑ i : Fin n, hbar ^ (i + 1) • g i` yields an automorphism of `M`. -/
noncomputable def linearEquivAddHbarPow
    {k M : Type*} [CommRing k] [AddCommGroup M] (n : ℕ) [Module (TruncSeries k n) M]
    (u : M ≃ₗ[TruncSeries k n] M) (g : Fin n → (M →ₗ[TruncSeries k n] M)) :
    M ≃ₗ[TruncSeries k n] M :=
  let B : M →ₗ[TruncSeries k n] M := ∑ i : Fin n, ((hbar k n) ^ (i : ℕ)) • g i
  let Y : M →ₗ[TruncSeries k n] M := hbar k n • (u.symm.toLinearMap ∘ₗ B)
  let S : M →ₗ[TruncSeries k n] M := ∑ m ∈ Finset.range (n + 1), (-Y) ^ m
  have hY : Y ^ (n + 1) = 0 := by
    rw [pow_hbar_smul_eq, hbar_pow_succ, zero_smul]
  have hF : u.toLinearMap + ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • g i =
      u.toLinearMap ∘ₗ (1 + Y) := by
    have hB : ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • g i = hbar k n • B := by
      simp only [B, Finset.smul_sum, smul_smul, pow_succ']
    rw [hB, LinearMap.comp_add]
    change u.toLinearMap + hbar k n • B = u.toLinearMap + u.toLinearMap ∘ₗ Y
    rw [LinearMap.comp_smul, ← LinearMap.comp_assoc, u.comp_symm, LinearMap.id_comp]
  LinearEquiv.ofLinearMap
    (u.toLinearMap + ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • g i)
    (S ∘ₗ u.symm.toLinearMap)
    (by
      rw [hF]
      change (u.toLinearMap * ((1 + Y) * S)) * u.symm.toLinearMap = 1
      rw [one_add_mul_geom_sum_neg hY, mul_one]
      exact u.comp_symm)
    (by
      rw [hF]
      change (S * (u.symm.toLinearMap * u.toLinearMap)) * (1 + Y) = 1
      rw [show u.symm.toLinearMap * u.toLinearMap = 1 from u.symm_comp, mul_one]
      exact geom_sum_neg_mul_one_add hY)

@[simp]
theorem toLinearMap_linearEquivAddHbarPow
    {k M : Type*} [CommRing k] [AddCommGroup M] (n : ℕ) [Module (TruncSeries k n) M]
    (u : M ≃ₗ[TruncSeries k n] M) (g : Fin n → (M →ₗ[TruncSeries k n] M)) :
    (linearEquivAddHbarPow n u g).toLinearMap =
      u.toLinearMap + ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • g i :=
  rfl

/-- Automatic invertibility of `R + ∑_{i=1}^n (hbar k n ^ i) • baseChangeTensorEnd φ_i`
as a `TruncSeries k n`-linear automorphism of
`DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n` whenever `R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V`. -/
noncomputable def deformTensorAutOfEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V)
    (φ : Fin n → (V ⊗[k] V →ₗ[k] V ⊗[k] V)) :
    DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n ≃ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n :=
  linearEquivAddHbarPow n
    ((TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V).symm.trans
      ((R.baseChange k (TruncSeries k n) (V ⊗[k] V) (V ⊗[k] V)).trans
        (TensorProduct.AlgebraTensorModule.distribBaseChange k (TruncSeries k n) V V)))
    fun i ↦ baseChangeTensorEnd (φ i)

@[simp]
theorem toLinearMap_deformTensorAutOfEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V)
    (φ : Fin n → (V ⊗[k] V →ₗ[k] V ⊗[k] V)) :
    (deformTensorAutOfEquiv R φ).toLinearMap =
      baseChangeTensorEnd R.toLinearMap +
        ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • baseChangeTensorEnd (φ i) :=
  rfl

theorem deformTensorAutOfEquiv_one_toLinearMap
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V)
    (φ : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (deformTensorAutOfEquiv R ![φ]).toLinearMap =
      baseChangeTensorEnd R.toLinearMap + hbar k 1 • baseChangeTensorEnd φ := by
  simp

/-- Automatic invertibility of any `TruncSeries k n`-linear endomorphism of
`DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n` whose degree-zero part is an equivalence
`R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V`. -/
noncomputable def deformTensorAutOfZeroEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (R' : DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n)
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V) :
    DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n ≃ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n :=
  deformTensorAutOfEquiv R fun i ↦ deformTensorEndEquiv R' i.succ

theorem toLinearMap_deformTensorAutOfZeroEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (R' : DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
      DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n)
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V)
    (h0 : deformTensorEndEquiv R' 0 = R.toLinearMap) :
    (deformTensorAutOfZeroEquiv R' R).toLinearMap = R' := by
  have hsum : R' = ∑ i : Fin (n + 1), ((hbar k n) ^ (i : ℕ)) •
      baseChangeTensorEnd (deformTensorEndEquiv R' i) := by
    simpa only [deformTensorEndEquiv_symm_apply] using
      ((deformTensorEndEquiv :
        (DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n →ₗ[TruncSeries k n]
          DeformMod k V n ⊗[TruncSeries k n] DeformMod k V n) ≃ₗ[k]
          (Fin (n + 1) → (V ⊗[k] V →ₗ[k] V ⊗[k] V))).symm_apply_apply R').symm
  rw [deformTensorAutOfZeroEquiv, toLinearMap_deformTensorAutOfEquiv]
  conv_rhs => rw [hsum, Fin.sum_univ_succ]
  rw [Fin.val_zero, pow_zero, one_smul, h0]
  simp

/-- Automatic invertibility of `f₀ + ∑_{i=1}^n (hbar k n ^ i) • baseChange (f_i)` as a
`TruncSeries k n`-linear automorphism of `DeformMod k V n` whenever `f₀ : V ≃ₗ[k] V`. -/
noncomputable def deformAutOfEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f₀ : V ≃ₗ[k] V) (f : Fin n → (V →ₗ[k] V)) :
    DeformMod k V n ≃ₗ[TruncSeries k n] DeformMod k V n :=
  linearEquivAddHbarPow n (f₀.baseChange k (TruncSeries k n) V V) fun i ↦
    (f i).baseChange (TruncSeries k n)

@[simp]
theorem toLinearMap_deformAutOfEquiv
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    (f₀ : V ≃ₗ[k] V) (f : Fin n → (V →ₗ[k] V)) :
    (deformAutOfEquiv f₀ f).toLinearMap =
      f₀.toLinearMap.baseChange (TruncSeries k n) +
        ∑ i : Fin n, ((hbar k n) ^ (i.1 + 1)) • (f i).baseChange (TruncSeries k n) :=
  rfl

private theorem linearEquivAddHbarPow_one_symm {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module (TruncSeries k 1) M] (u : M ≃ₗ[TruncSeries k 1] M)
    (g : M →ₗ[TruncSeries k 1] M) :
    (linearEquivAddHbarPow 1 u ![g]).symm.toLinearMap =
      u.symm.toLinearMap - hbar k 1 • (u.symm.toLinearMap ∘ₗ g ∘ₗ u.symm.toLinearMap) := by
  change (∑ m ∈ Finset.range 2, (-(hbar k 1 • (u.symm.toLinearMap ∘ₗ
    ∑ i : Fin 1, ((hbar k 1) ^ (i : ℕ)) • (![g] i)))) ^ m) ∘ₗ u.symm.toLinearMap = _
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    Fin.sum_univ_one, Fin.val_zero, one_smul, Matrix.cons_val_zero, LinearMap.add_comp,
    zero_add, LinearMap.neg_comp, LinearMap.smul_comp, LinearMap.comp_assoc, sub_eq_add_neg]
  congr 1

@[simp]
theorem deformAutOfEquiv_one_symm_toLinearMap
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (g : V →ₗ[k] V) :
    (deformAutOfEquiv (LinearEquiv.refl k V) ![g]).symm.toLinearMap =
      LinearMap.id - hbar k 1 • g.baseChange (TruncSeries k 1) := by
  have h1 : (LinearEquiv.baseChange k (TruncSeries k 1) V V
      (LinearEquiv.refl k V)).symm.toLinearMap = LinearMap.id := by
    ext x
    simp
  have h2 : (fun i : Fin 1 ↦ (![g] i).baseChange (TruncSeries k 1)) =
      ![g.baseChange (TruncSeries k 1)] := by
    ext i x
    fin_cases i
    rfl
  rw [deformAutOfEquiv, h2, linearEquivAddHbarPow_one_symm, h1, LinearMap.comp_id,
    LinearMap.id_comp]

@[simp]
theorem deformTensorAutOfEquiv_one_symm_toLinearMap
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V) (φ : V ⊗[k] V →ₗ[k] V ⊗[k] V) :
    (deformTensorAutOfEquiv R ![φ]).symm.toLinearMap =
      baseChangeTensorEnd R.symm.toLinearMap -
        hbar k 1 • baseChangeTensorEnd (R.symm.toLinearMap ∘ₗ φ ∘ₗ R.symm.toLinearMap) := by
  have h1 : (((TensorProduct.AlgebraTensorModule.distribBaseChange
      k (TruncSeries k 1) V V).symm.trans
      ((R.baseChange k (TruncSeries k 1) (V ⊗[k] V) (V ⊗[k] V)).trans
        (TensorProduct.AlgebraTensorModule.distribBaseChange
          k (TruncSeries k 1) V V))).symm).toLinearMap =
      baseChangeTensorEnd R.symm.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, baseChangeTensorEnd, LinearMap.coe_comp, Function.comp_apply]
    congr 1
  have h2 : (fun i : Fin 1 ↦ baseChangeTensorEnd (n := 1) (![φ] i)) =
      ![baseChangeTensorEnd (n := 1) φ] := by
    ext i x
    fin_cases i
    rfl
  rw [deformTensorAutOfEquiv, h2, linearEquivAddHbarPow_one_symm, h1,
    ← baseChangeTensorEnd_comp, ← baseChangeTensorEnd_comp]

end Invertibility

end Papers.arxiv_2305_04173
