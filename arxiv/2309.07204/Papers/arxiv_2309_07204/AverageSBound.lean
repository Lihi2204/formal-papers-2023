module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.Basic

import Papers.arxiv_2309_07204.HeightPrerequisites
import Papers.arxiv_2309_07204.MinimalPolyBounds
import Papers.arxiv_2309_07204.TorsionPointwiseBound
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Average Bounds on $|S_\ell(K, Z)|$ over Number Field Families

This module formalizes the main average bound of Section 4 (`\label{letaBound}`, Lemma 4.1) of
Koymans and Thorner, *Bounds for moments of $\ell$-torsion in class groups*
(`TorsionV7.tex`), combining the height prerequisites of
`Papers.arxiv_2309_07204.HeightPrerequisites` with the minimal polynomial properties of
`Papers.arxiv_2309_07204.MinimalPolyBounds`.

## Main declarations

- `Papers.arxiv_2309_07204.finite_support_relDegOnePowerGenSet`:
  finiteness of the set of extensions $K \in \mathscr{F}_k^d$ for which $S_\ell(K, Z)$ is
  nonempty.
- `Papers.arxiv_2309_07204.exists_sum_ncard_relDegOnePowerGenSet_le`:
  uniform `finsum` average upper bound
  $\sum_{K \in \mathcal{S}} |S_\ell(K, Z)| \ll_{k, d, \ell, \varepsilon}
    Z^{d - 1 + 2/\ell + \varepsilon}$ for every subfamily $\mathcal{S} \subseteq \mathscr{F}_k^d$
  and every $Z \ge 1$ (Lemma 4.1, `\label{letaBound}`).
- `Papers.arxiv_2309_07204.exists_finset_sum_ncard_relDegOnePowerGenSet_le`:
  finite-sum (`Finset`) specialization of Lemma 4.1 for any finite subfamily of $\mathscr{F}_k^d$.
- `Papers.arxiv_2309_07204.rat_averageSBound_witness`:
  concrete base-case ($d = 1$) witness over $\mathbb{Q}$.
- `Papers.arxiv_2309_07204.gaussianRationals_averageSBound_witness`:
  intended-domain quadratic ($d = 2, \ell = 2$) witness on $\mathbb{Q}(i) \subseteq \mathbb{C}$
  exhibiting $1 \le |S_2(K, 25)|$, strict positivity of the `finsum` over
  $\mathscr{F}_{\mathbb{Q}}^2(\mathbb{C})$ at $Z = 25$, and Lemma 4.1.

## Source correspondence

- `TorsionV7.tex`, Section 4, Lemma 4.1 (`\label{letaBound}`,
  lines 431–435, 516–526):
  `finite_support_relDegOnePowerGenSet`, `exists_sum_ncard_relDegOnePowerGenSet_le`,
  `exists_finset_sum_ncard_relDegOnePowerGenSet_le`.

## Formalization notes

None in Lemma 4.1 (`\label{letaBound}`).
-/

public section

open Height Ideal IsDedekindDomain Module NumberField Polynomial
open scoped NumberField Pointwise WithZero nonZeroDivisors

namespace Papers.arxiv_2309_07204

/-! ### 1. Average bound on $|S_\ell(K, Z)|$ (`\label{letaBound}`, Lemma 4.1) -/

section AverageBound

/-- Given a fractional ideal `I` of `k` and a cutoff `X ≥ 1`, the number of `a : k` with
`Height.mulHeight₁ a ≤ X` and `a 𝓞 k = I` is bounded by `C_u * X ^ δ`. -/
private lemma ncard_fixed_spanSingleton_le {k : Type*} [Field k] [NumberField k]
    {δ C_u : ℝ} (hC_u : 0 < C_u)
    (hunit : ∀ {a : k}, a ≠ 0 → ∀ {X : ℝ}, Height.mulHeight₁ a ≤ X →
      (({u : (𝓞 k)ˣ | Height.mulHeight₁ (a * (u : k)) ≤ X}).ncard : ℝ) ≤ C_u * X ^ δ)
    (I : FractionalIdeal (𝓞 k)⁰ k) {X : ℝ} (hX1 : 1 ≤ X) :
    (({a : k | Height.mulHeight₁ a ≤ X ∧
      FractionalIdeal.spanSingleton (𝓞 k)⁰ a = I}).ncard : ℝ) ≤ C_u * X ^ δ := by
  classical
  set S : Set k := {a : k | Height.mulHeight₁ a ≤ X ∧
    FractionalIdeal.spanSingleton (𝓞 k)⁰ a = I}
  rcases S.eq_empty_or_nonempty with hemp | ⟨a₀, ha₀_ht, ha₀_id⟩
  · rw [hemp, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg hC_u.le (Real.rpow_nonneg (zero_le_one.trans hX1) δ)
  · rcases eq_or_ne a₀ 0 with rfl | ha₀0
    · have hI0 : I = 0 := by simpa using ha₀_id.symm
      have hsub : S ⊆ {0} := by
        intro a ⟨_, ha_id⟩
        rw [Set.mem_singleton_iff]
        exact FractionalIdeal.spanSingleton_eq_zero_iff.mp (ha_id.trans hI0)
      have h1 : (S.ncard : ℝ) ≤ 1 := by
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans_eq
          (Set.ncard_singleton 0)
      have hunit1 : 1 ≤ (({u : (𝓞 k)ˣ | Height.mulHeight₁ ((1 : k) * (u : k)) ≤ X}).ncard : ℝ) := by
        have hmem : (1 : (𝓞 k)ˣ) ∈ {u : (𝓞 k)ˣ | Height.mulHeight₁ ((1 : k) * (u : k)) ≤ X} := by
          simpa using hX1
        have hpos : 0 < ({u : (𝓞 k)ˣ | Height.mulHeight₁ ((1 : k) * (u : k)) ≤ X}).ncard :=
          Set.ncard_pos (finite_units_mul_mulHeight₁_le (F := k) one_ne_zero X) |>.mpr ⟨1, hmem⟩
        exact_mod_cast hpos
      exact h1.trans (hunit1.trans (hunit one_ne_zero (by simpa using hX1)))
    · let U : Set (𝓞 k)ˣ := {u : (𝓞 k)ˣ | Height.mulHeight₁ (a₀ * (u : k)) ≤ X}
      have hUfin : U.Finite := finite_units_mul_mulHeight₁_le (F := k) ha₀0 X
      have hsub : S ⊆ (fun u : (𝓞 k)ˣ ↦ a₀ * (u : k)) '' U := by
        intro a ⟨ha_ht, ha_id⟩
        have hspan : FractionalIdeal.spanSingleton (𝓞 k)⁰ (a / a₀) = 1 := by
          rw [← FractionalIdeal.spanSingleton_div_spanSingleton, ha_id, ha₀_id,
            div_self (by rw [← ha₀_id]; exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha₀0)]
        have ha_ne : a / a₀ ≠ 0 := by
          intro h0; rw [h0, map_zero] at hspan; exact zero_ne_one hspan
        have hall_eq : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (a / a₀) = 1 := fun v ↦ by
          have hlog := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation k v
            (Units.mk0 (a / a₀) ha_ne)
          rw [coe_toPrincipalIdeal, Units.val_mk0, hspan, FractionalIdeal.count_one] at hlog
          have hlog0 : WithZero.log (v.valuation k (a / a₀)) = 0 := by omega
          have hval_ne : v.valuation k (a / a₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha_ne
          rw [← WithZero.exp_log hval_ne, hlog0, WithZero.exp_zero]
        obtain ⟨u₁, hu₁⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (a / a₀)
          (fun v ↦ (hall_eq v).le)
        obtain ⟨u₂, hu₂⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k ((a / a₀)⁻¹)
          (fun v ↦ by rw [map_inv₀, hall_eq v, inv_one])
        have hmul1 : u₁ * u₂ = 1 := by
          apply RingOfIntegers.ext
          change algebraMap (𝓞 k) k u₁ * algebraMap (𝓞 k) k u₂ = 1
          rw [hu₁, hu₂]
          exact mul_inv_cancel₀ ha_ne
        let u : (𝓞 k)ˣ := ⟨u₁, u₂, hmul1, mul_comm u₁ u₂ ▸ hmul1⟩
        have hua : a₀ * (u : k) = a := by
          change a₀ * algebraMap (𝓞 k) k u₁ = a
          rw [hu₁, mul_div_cancel₀ a ha₀0]
        refine ⟨u, ?_, hua⟩
        change Height.mulHeight₁ (a₀ * (u : k)) ≤ X
        rwa [hua]
      have hcard : S.ncard ≤ U.ncard :=
        (Set.ncard_le_ncard hsub (hUfin.image _)).trans (Set.ncard_image_le hUfin)
      have hcardR : (S.ncard : ℝ) ≤ (U.ncard : ℝ) := by exact_mod_cast hcard
      exact hcardR.trans (hunit ha₀0 ha₀_ht)

/-- Any nonzero ideal `D` containing a prime power `p ^ ℓ` equals `p ^ j` for some `j ≤ ℓ`. -/
private lemma eq_prime_pow_of_prime_pow_le {k : Type*} [Field k] [NumberField k]
    (p : HeightOneSpectrum (𝓞 k)) (ℓ : ℕ) {D : Ideal (𝓞 k)} (hD : p.asIdeal ^ ℓ ≤ D) :
    ∃ j : Fin (ℓ + 1), D = p.asIdeal ^ j.1 := by
  classical
  have hD0 : D ≠ ⊥ := fun hbot ↦ pow_ne_zero ℓ p.ne_bot (le_bot_iff.mp (hbot ▸ hD))
  have hD_coe : (D : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hD0
  have hp_coe : ((p.asIdeal ^ ℓ : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero ℓ p.ne_bot)
  have hle_coe : ((p.asIdeal ^ ℓ : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) ≤
      (D : FractionalIdeal (𝓞 k)⁰ k) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal (K := k)).mpr hD
  have hcount_le : ∀ v : HeightOneSpectrum (𝓞 k),
      FractionalIdeal.count k v (D : FractionalIdeal (𝓞 k)⁰ k) ≤
        FractionalIdeal.count k v ((p.asIdeal ^ ℓ : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) :=
    fun v ↦ FractionalIdeal.count_mono k v hp_coe hle_coe
  have hcount_pow : ∀ (m : ℕ) (v : HeightOneSpectrum (𝓞 k)),
      FractionalIdeal.count k v ((p.asIdeal ^ m : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) =
        if v = p then (m : ℤ) else 0 := fun m v ↦ by
    rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow k v m,
      FractionalIdeal.count_coeIdeal k v p.ne_bot]
    by_cases hv : v = p
    · subst hv
      simp [Associates.count_self (Associates.irreducible_mk.mpr v.prime.irreducible)]
    · simp only [hv, ↓reduceIte]
      have hne_a : Associates.mk v.asIdeal ≠ Associates.mk p.asIdeal := fun heq ↦
        hv (HeightOneSpectrum.ext
          (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp heq)))
      rw [Associates.count_eq_zero_of_ne (Associates.irreducible_mk.mpr v.prime.irreducible)
        (Associates.irreducible_mk.mpr p.prime.irreducible) hne_a]
      simp
  have hcount_nn : ∀ v : HeightOneSpectrum (𝓞 k),
      0 ≤ FractionalIdeal.count k v (D : FractionalIdeal (𝓞 k)⁰ k) := fun v ↦ by
    rw [FractionalIdeal.count_coeIdeal k v hD0]
    exact Nat.cast_nonneg _
  let j_int : ℤ := FractionalIdeal.count k p (D : FractionalIdeal (𝓞 k)⁰ k)
  have hj0 : 0 ≤ j_int := hcount_nn p
  have hjℓ : j_int ≤ (ℓ : ℤ) := by
    have h := hcount_le p
    simpa [hcount_pow ℓ p] using h
  let j : ℕ := j_int.toNat
  have hj_eq : (j : ℤ) = j_int := Int.toNat_of_nonneg hj0
  have hj_lt : j < ℓ + 1 := by omega
  refine ⟨⟨j, hj_lt⟩, ?_⟩
  apply FractionalIdeal.coeIdeal_injective (K := k)
  let I₁ : (FractionalIdeal (𝓞 k)⁰ k)ˣ := Units.mk0 (D : FractionalIdeal (𝓞 k)⁰ k) hD_coe
  let I₂ : (FractionalIdeal (𝓞 k)⁰ k)ˣ :=
    Units.mk0 ((p.asIdeal ^ j : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)
      (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero j p.ne_bot))
  suffices hI : I₁ = I₂ from congrArg Units.val hI
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  change FractionalIdeal.count k v (D : FractionalIdeal (𝓞 k)⁰ k) =
    FractionalIdeal.count k v ((p.asIdeal ^ j : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)
  rw [hcount_pow j v]
  by_cases hv : v = p
  · subst hv
    simpa using hj_eq.symm
  · simp only [hv, ↓reduceIte]
    have hle := hcount_le v
    simp only [hcount_pow ℓ v, hv, ↓reduceIte] at hle
    exact le_antisymm hle (hcount_nn v)

/-- For a fixed prime `p₂`, exponent `ℓ`, class-group representative family `C_rep`, and cutoff
`X ≥ 1`, the set of nonzero denominators `t' ∈ 𝓞 k` with `Height.mulHeight₁ (t' : k) ≤ X` and
`Ideal.span {t'} = p₂ ^ j * C_rep i` (`j ≤ ℓ`) has cardinality at most
`((ℓ + 1) * NumberField.classNumber k) * (C_u * X ^ δ)`. -/
private lemma ncard_denom_with_prime_pow_le {k : Type*} [Field k] [NumberField k]
    {δ C_u : ℝ} (hC_u : 0 < C_u)
    (hunit : ∀ {a : k}, a ≠ 0 → ∀ {X : ℝ}, Height.mulHeight₁ a ≤ X →
      (({u : (𝓞 k)ˣ | Height.mulHeight₁ (a * (u : k)) ≤ X}).ncard : ℝ) ≤ C_u * X ^ δ)
    (C_rep : Fin (NumberField.classNumber k) → Ideal (𝓞 k))
    (p₂ : HeightOneSpectrum (𝓞 k)) (ℓ : ℕ) {X : ℝ} (hX1 : 1 ≤ X) :
    let T_den : Set (𝓞 k) :=
      {t' : 𝓞 k | t' ≠ 0 ∧ Height.mulHeight₁ (t' : k) ≤ X ∧
        ∃ (j : Fin (ℓ + 1)) (i : Fin (NumberField.classNumber k)),
          Ideal.span {t'} = p₂.asIdeal ^ j.1 * C_rep i}
    (T_den.ncard : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * (NumberField.classNumber k : ℝ) * (C_u * X ^ δ) := by
  classical
  intro T_den
  let B (j : Fin (ℓ + 1)) (i : Fin (NumberField.classNumber k)) : Set k :=
    {a : k | Height.mulHeight₁ a ≤ X ∧
      FractionalIdeal.spanSingleton (𝓞 k)⁰ a =
        ((p₂.asIdeal ^ j.1 * C_rep i : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)}
  have hB_fin : ∀ j i, (B j i).Finite := fun j i ↦
    (NumberField.finite_setOfPred_mulHeight₁_le k X).subset fun _ h ↦ h.1
  have hsub : ((fun t' : 𝓞 k ↦ (t' : k)) '' T_den) ⊆
      ⋃ j : Fin (ℓ + 1), ⋃ i : Fin (NumberField.classNumber k), B j i := by
    rintro _ ⟨t', ⟨_, ht'_ht, j, i, hspan⟩, rfl⟩
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, ht'_ht, ?_⟩⟩
    rw [← FractionalIdeal.coeIdeal_span_singleton, hspan]
  have hunion_fin : (⋃ j : Fin (ℓ + 1), ⋃ i : Fin (NumberField.classNumber k), B j i).Finite :=
    Set.finite_iUnion fun j ↦ Set.finite_iUnion fun i ↦ hB_fin j i
  have hbiUnion_le : ∀ {α : Type} [Fintype α] (f : α → Set k),
      (⋃ x : α, f x).ncard ≤ ∑ x : α, (f x).ncard := by
    intro α _ f
    have heq : (⋃ x : α, f x) = ⋃ x ∈ (Finset.univ : Finset α), f x := by simp
    rw [heq]
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hcard_nat : T_den.ncard ≤
      ∑ j : Fin (ℓ + 1), ∑ i : Fin (NumberField.classNumber k), (B j i).ncard := by
    have hinj : Function.Injective (fun t' : 𝓞 k ↦ (t' : k)) := fun _ _ h ↦ RingOfIntegers.ext h
    rw [← Set.ncard_image_of_injective T_den hinj]
    exact (Set.ncard_le_ncard hsub hunion_fin).trans
      ((hbiUnion_le (fun j ↦ ⋃ i, B j i)).trans
        (Finset.sum_le_sum fun j _ ↦ hbiUnion_le (B j)))
  calc (T_den.ncard : ℝ)
      ≤ ∑ j : Fin (ℓ + 1), ∑ i : Fin (NumberField.classNumber k), ((B j i).ncard : ℝ) := by
          exact_mod_cast hcard_nat
    _ ≤ ∑ _j : Fin (ℓ + 1), ∑ _i : Fin (NumberField.classNumber k), (C_u * X ^ δ) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            ncard_fixed_spanSingleton_le hC_u hunit _ hX1
    _ = ((ℓ + 1 : ℕ) : ℝ) * (NumberField.classNumber k : ℝ) * (C_u * X ^ δ) := by
          simp [Finset.sum_const, mul_assoc]

/-- Norm upper bound on the underlying base primes `𝔓₁ ∩ 𝓞 k` and `𝔓₂ ∩ 𝓞 k` in terms of
`Height.mulHeight₁ α`: both have `absNorm ^ ℓ ≤ Height.mulHeight₁ α`. -/
private lemma absNorm_under_pow_le_mulHeight₁ {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₁ : 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K)
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    ((Ideal.absNorm (𝔓₁.asIdeal.under (𝓞 k)) : ℝ) ^ ℓ ≤ Height.mulHeight₁ α) ∧
    ((Ideal.absNorm (𝔓₂.asIdeal.under (𝓞 k)) : ℝ) ^ ℓ ≤ Height.mulHeight₁ α) := by
  have hden_of : ∀ {β : K} {Q₁ Q₂ : HeightOneSpectrum (𝓞 K)}, Q₁ ≠ Q₂ →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ β =
        ((Q₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
          (Q₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ →
      Q₂.asIdeal ^ ℓ = Algebra.denIdeal K β := by
    intro β Q₁ Q₂ hneQ hβ
    have hval_β := valuation_of_spanSingleton_eq_prime_div_pow hneQ hβ
    refine le_antisymm ?_ ?_
    · intro r hr
      rw [Algebra.mem_denIdeal_iff]
      have hall : ∀ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (algebraMap (𝓞 K) K r * β) ≤ 1 := fun w ↦ by
        rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
        by_cases h1 : w = Q₁
        · rw [(hval_β w).1 h1]
          exact mul_le_one' (w.intValuation_le_one r)
            (WithZero.exp_le_exp.mpr (by omega : -(ℓ : ℤ) ≤ 0))
        · by_cases h2 : w = Q₂
          · subst h2
            rw [(hval_β w).2.1 rfl]
            have hr_val : w.intValuation r ≤ WithZero.exp (-(ℓ : ℤ)) :=
              (w.intValuation_le_pow_iff_mem r ℓ).mpr hr
            calc w.intValuation r * WithZero.exp (ℓ : ℤ)
                ≤ WithZero.exp (-(ℓ : ℤ)) * WithZero.exp (ℓ : ℤ) :=
                  mul_le_mul_left hr_val _
              _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
          · rw [(hval_β w).2.2 h1 h2, mul_one]
            exact w.intValuation_le_one r
      obtain ⟨s, hs⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hall
      exact ⟨s, hs.symm⟩
    · intro r hr
      obtain ⟨s, hs⟩ := (Algebra.mem_denIdeal_iff K).mp hr
      rw [← Q₂.intValuation_le_pow_iff_mem r ℓ]
      have hval1 : Q₂.intValuation r * WithZero.exp (ℓ : ℤ) ≤ 1 := by
        have h1 : Q₂.valuation K (algebraMap (𝓞 K) K r * β) ≤ 1 := by
          rw [hs, HeightOneSpectrum.valuation_of_algebraMap]
          exact Q₂.intValuation_le_one s
        rwa [map_mul, HeightOneSpectrum.valuation_of_algebraMap, (hval_β Q₂).2.1 rfl] at h1
      have hmul := mul_le_mul_left hval1 (WithZero.exp (-(ℓ : ℤ)))
      rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
        one_mul] at hmul
      exact hmul
  have hden2 : 𝔓₂.asIdeal ^ ℓ = Algebra.denIdeal K α := hden_of hne hα
  have hα_inv : FractionalIdeal.spanSingleton (𝓞 K)⁰ α⁻¹ =
      ((𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ := by
    rw [← FractionalIdeal.spanSingleton_inv, hα, ← inv_pow, mul_inv, inv_inv, mul_comm]
  have hden1 : 𝔓₁.asIdeal ^ ℓ = Algebra.denIdeal K α⁻¹ := hden_of hne.symm hα_inv
  have hnorm2_K : (Ideal.absNorm 𝔓₂.asIdeal : ℝ) ^ ℓ ≤ Height.mulHeight₁ α := by
    have h := absNorm_denIdeal_le_mulHeight₁ α
    rw [← hden2, map_pow, Nat.cast_pow] at h
    exact h
  have hnorm1_K : (Ideal.absNorm 𝔓₁.asIdeal : ℝ) ^ ℓ ≤ Height.mulHeight₁ α := by
    have h := absNorm_denIdeal_le_mulHeight₁ α⁻¹
    rw [Height.mulHeight₁_inv, ← hden1, map_pow, Nat.cast_pow] at h
    exact h
  have _ : 𝔓₁.asIdeal.LiesOver (𝔓₁.asIdeal.under (𝓞 k)) := ⟨rfl⟩
  have _ : 𝔓₂.asIdeal.LiesOver (𝔓₂.asIdeal.under (𝓞 k)) := ⟨rfl⟩
  have hnorm1_eq : Ideal.absNorm (𝔓₁.asIdeal.under (𝓞 k)) = Ideal.absNorm 𝔓₁.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 k) (S := 𝓞 K) (p := 𝔓₁.asIdeal.under (𝓞 k))
      (q := 𝔓₁.asIdeal)
    rw [(NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₁).2, pow_one] at h
    exact h
  have hnorm2_eq : Ideal.absNorm (𝔓₂.asIdeal.under (𝓞 k)) = Ideal.absNorm 𝔓₂.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 k) (S := 𝓞 K) (p := 𝔓₂.asIdeal.under (𝓞 k))
      (q := 𝔓₂.asIdeal)
    rw [(NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₂).2, pow_one] at h
    exact h
  exact ⟨hnorm1_eq.symm ▸ hnorm1_K, hnorm2_eq.symm ▸ hnorm2_K⟩

/-- The set of monic degree-`d` polynomials over `k` whose coefficients all have height at most
`B` is finite. -/
private lemma finite_monic_deg_coeff_height_le (k : Type*) [Field k] [NumberField k]
    (d : ℕ) (B : ℝ) :
    {f : k[X] | f.Monic ∧ f.natDegree = d ∧ ∀ i : ℕ, Height.mulHeight₁ (f.coeff i) ≤ B}.Finite := by
  let S_c : Set k := {c : k | Height.mulHeight₁ c ≤ B}
  have hSc : S_c.Finite := NumberField.finite_setOfPred_mulHeight₁_le k B
  let P_c : Set (Fin d → k) := Set.pi Set.univ (fun _ : Fin d ↦ S_c)
  have hPc : P_c.Finite := Set.Finite.pi fun _ ↦ hSc
  refine (hPc.image (fun c : Fin d → k ↦
      X ^ d + ∑ i : Fin d, Polynomial.monomial i.1 (c i))).subset fun f ⟨hmon, hdeg, hht⟩ ↦ ?_
  refine ⟨fun i : Fin d ↦ f.coeff i.1, fun i _ ↦ hht i.1, ?_⟩
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hn : n < d
  · have hnd : n ≠ d := ne_of_lt hn
    simp only [hnd, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj ↦ by simp [Fin.ext_iff.not.mp hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · have hge : d ≤ n := Nat.le_of_not_lt hn
    have hsum0 : ∑ i : Fin d, (if i.1 = n then f.coeff i.1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ n by omega]
    rw [hsum0, add_zero]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp [← hdeg, hmon.coeff_natDegree]
    · simp [ne_of_gt hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]

/-- Every `α ∈ relDegOnePowerGenSet k K.1 ℓ Z` determines `K` uniquely as
`IntermediateField.adjoin k {(α : Ω)}` and has `minpoly k (α : Ω) = minpoly k α`. -/
private lemma adjoin_coe_eq_of_mem_relDegOnePowerGenSet {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Z : ℝ}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}}
    {α : K.1} (hα : α ∈ relDegOnePowerGenSet k K.1 ℓ Z) :
    IntermediateField.adjoin k {(α : Ω)} = K.1 ∧
      minpoly k (α : Ω) = minpoly k α := by
  obtain ⟨_, 𝔓₁, h𝔓₁, 𝔓₂, _, hne, hspan⟩ := (mem_relDegOnePowerGenSet_iff).mp hα
  have hprim := adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow hℓ h𝔓₁ hne hspan
  have hmin : minpoly k (α : Ω) = minpoly k α :=
    minpoly.algHom_eq K.1.val K.1.val.injective α
  have hadj : IntermediateField.adjoin k {(α : Ω)} = K.1 := by
    have hle : IntermediateField.adjoin k {(α : Ω)} ≤ K.1 :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr α.2)
    refine le_antisymm hle fun x hx ↦ ?_
    have hmem_top : (⟨x, hx⟩ : K.1) ∈ (⊤ : IntermediateField k K.1) := trivial
    rw [← hprim.1] at hmem_top
    have himg : IntermediateField.map K.1.val (IntermediateField.adjoin k {α}) =
        IntermediateField.adjoin k {(α : Ω)} := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    rw [← himg]
    exact ⟨⟨x, hx⟩, hmem_top, rfl⟩
  exact ⟨hadj, hmin⟩

/-- **Support finiteness for Lemma 4.1**: For every degree `d`, exponent `ℓ ≥ 1`, and real cutoff
`Z`, only finitely many extensions `K ∈ NumberField.extFamily k Ω d` have nonempty
`relDegOnePowerGenSet k K.1 ℓ Z`. -/
theorem finite_support_relDegOnePowerGenSet {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Z : ℝ) :
    {K ∈ NumberField.extFamily k Ω d |
      (relDegOnePowerGenSet k K.1 ℓ Z).Nonempty}.Finite := by
  classical
  let B : ℝ := (2 : ℝ) ^ (d * Module.finrank ℚ k) * Z
  let P_all : Set k[X] :=
    {f : k[X] | f.Monic ∧ f.natDegree = d ∧ ∀ i : ℕ, Height.mulHeight₁ (f.coeff i) ≤ B}
  have hP_fin : P_all.Finite := finite_monic_deg_coeff_height_le k d B
  let R_all : Set Ω := ⋃ f ∈ P_all, (f.map (algebraMap k Ω)).roots.toFinset
  have hR_fin : R_all.Finite := hP_fin.biUnion fun f _ ↦ Finset.finite_toSet _
  refine (hR_fin.image fun r : Ω ↦ IntermediateField.adjoin k {r}).preimage
    (fun K₁ _ K₂ _ h ↦ Subtype.ext h) |>.subset ?_
  intro K ⟨hKd, ⟨α, hα⟩⟩
  obtain ⟨hadj, hmin⟩ := adjoin_coe_eq_of_mem_relDegOnePowerGenSet hℓ hα
  obtain ⟨hht, 𝔓₁, h𝔓₁, 𝔓₂, _, hne, hspan⟩ := (mem_relDegOnePowerGenSet_iff).mp hα
  have hprim := adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow hℓ h𝔓₁ hne hspan
  have hdeg : (minpoly k α).natDegree = d := hprim.2.trans (NumberField.mem_extFamily_iff.mp hKd)
  have hf_mem : minpoly k α ∈ P_all := by
    refine ⟨minpoly.monic (Algebra.IsIntegral.isIntegral α), hdeg, fun i ↦ ?_⟩
    have hle := mulHeight₁_coeff_minpoly_le hprim.1 i
    rw [NumberField.mem_extFamily_iff.mp hKd] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hht (by positivity))
  have hr_mem : (α : Ω) ∈ R_all := by
    refine Set.mem_biUnion hf_mem ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots ((minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _).ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, ← hmin]
    exact minpoly.aeval k (α : Ω)
  exact ⟨(α : Ω), hr_mem, hadj⟩

/-- The disjoint union of `relDegOnePowerGenSet k K.1 ℓ Z` over all `K ∈ 𝒮` embeds into `Ω` via
the inclusion `(K, α) ↦ (α : Ω)`, and the fibers over `minpoly k (α : Ω)` have size at most `d`.
-/
private lemma ncard_sigma_relDegOnePowerGenSet_le_mul_ncard_minpoly {k Ω : Type*} [Field k]
    [NumberField k] [Field Ω] [Algebra k Ω] {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Z : ℝ)
    (𝒮 : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (h𝒮 : 𝒮 ⊆ NumberField.extFamily k Ω d)
    (P : Set k[X]) (hPfin : P.Finite)
    (hPdeg : ∀ f ∈ P, f.Monic ∧ f.natDegree = d)
    (hmap : ∀ K ∈ 𝒮, ∀ α ∈ relDegOnePowerGenSet k K.1 ℓ Z, minpoly k α ∈ P) :
    (∑ᶠ K ∈ 𝒮, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) ≤
      (d : ℝ) * (P.ncard : ℝ) := by
  classical
  let supp : Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
    {K ∈ 𝒮 | (relDegOnePowerGenSet k K.1 ℓ Z).Nonempty}
  have hsupp_fin : supp.Finite :=
    (finite_support_relDegOnePowerGenSet (k := k) (Ω := Ω) hℓ Z).subset
      fun K ⟨hKS, hne⟩ ↦ ⟨h𝒮 hKS, hne⟩
  have hfinsum_eq :
      (∑ᶠ K ∈ 𝒮, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) =
        ∑ K ∈ hsupp_fin.toFinset, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ) := by
    refine finsum_mem_eq_sum_of_inter_support_eq
      (fun K : {F : IntermediateField k Ω // FiniteDimensional k F} ↦
        ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) ?_
    ext K
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Nat.cast_eq_zero,
      Finset.mem_coe, hsupp_fin.mem_toFinset, supp, Set.mem_ofPred_eq]
    have hpos : (relDegOnePowerGenSet k K.1 ℓ Z).ncard ≠ 0 ↔
        (relDegOnePowerGenSet k K.1 ℓ Z).Nonempty := by
      rw [← Nat.pos_iff_ne_zero]
      exact Set.ncard_pos (finite_relDegOnePowerGenSet k K.1 ℓ Z)
    tauto
  rw [hfinsum_eq]
  let R : Set Ω := ⋃ f ∈ P, (f.map (algebraMap k Ω)).roots.toFinset
  have hR_card : R.ncard ≤ d * P.ncard := by
    have hR_eq : R = ⋃ f ∈ hPfin.toFinset, ((f.map (algebraMap k Ω)).roots.toFinset : Set Ω) := by
      ext x; simp [R, hPfin.mem_toFinset]
    rw [hR_eq]
    calc (⋃ f ∈ hPfin.toFinset, ((f.map (algebraMap k Ω)).roots.toFinset : Set Ω)).ncard
        ≤ ∑ f ∈ hPfin.toFinset, ((f.map (algebraMap k Ω)).roots.toFinset : Set Ω).ncard := by
          refine Finset.induction_on hPfin.toFinset ?_ ?_
          · simp
          · intro f s hfs ih
            rw [Finset.set_biUnion_insert, Finset.sum_insert hfs]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ _f ∈ hPfin.toFinset, d := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          rw [Set.ncard_coe_finset]
          have hfd := hPdeg f (hPfin.mem_toFinset.mp hf)
          calc (f.map (algebraMap k Ω)).roots.toFinset.card
              ≤ (f.map (algebraMap k Ω)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (f.map (algebraMap k Ω)).natDegree := Polynomial.card_roots' _
            _ = d := by
                rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k Ω).injective, hfd.2]
      _ = d * P.ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card P hPfin]
  have hdisj_sum :
      (∑ K ∈ hsupp_fin.toFinset, (relDegOnePowerGenSet k K.1 ℓ Z).ncard) ≤ R.ncard := by
    let F_set : {F : IntermediateField k Ω // FiniteDimensional k F} → Set Ω :=
      fun K ↦ Subtype.val '' relDegOnePowerGenSet k K.1 ℓ Z
    have hF_fin : ∀ K, (F_set K).Finite := fun K ↦
      (finite_relDegOnePowerGenSet k K.1 ℓ Z).image _
    have hF_card : ∀ K, (F_set K).ncard = (relDegOnePowerGenSet k K.1 ℓ Z).ncard := fun K ↦
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hF_disj : ∀ K₁ K₂, K₁ ≠ K₂ → Disjoint (F_set K₁) (F_set K₂) := by
      intro K₁ K₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨α₁, hα₁, rfl⟩ ⟨α₂, hα₂, hx⟩
      have h1 := (adjoin_coe_eq_of_mem_relDegOnePowerGenSet hℓ hα₁).1
      have h2 := (adjoin_coe_eq_of_mem_relDegOnePowerGenSet hℓ hα₂).1
      rw [hx] at h2
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hF_sub : (⋃ K ∈ hsupp_fin.toFinset, F_set K) ⊆ R := by
      intro x hx
      obtain ⟨K, hK, α, hα, rfl⟩ := Set.mem_iUnion₂.mp hx
      have hKS : K ∈ 𝒮 := (hsupp_fin.mem_toFinset.mp hK).1
      have hfP : minpoly k α ∈ P := hmap K hKS α hα
      have hmin := (adjoin_coe_eq_of_mem_relDegOnePowerGenSet hℓ hα).2
      refine Set.mem_biUnion hfP ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots ((minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, ← hmin]
      exact minpoly.aeval k (α : Ω)
    have hR_fin : R.Finite := hPfin.biUnion fun _ _ ↦ Finset.finite_toSet _
    have hsum_eq : ∀ s : Finset {F : IntermediateField k Ω // FiniteDimensional k F},
        (∑ K ∈ s, (F_set K).ncard) = (⋃ K ∈ s, F_set K).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert K t hKt ih =>
        rw [Finset.sum_insert hKt, Finset.set_biUnion_insert]
        have hdisj_K : Disjoint (F_set K) (⋃ K' ∈ t, F_set K') := by
          rw [Set.disjoint_iUnion₂_right]
          intro K' hK'
          exact hF_disj K K' (fun h ↦ hKt (h ▸ hK'))
        have ht_fin : (⋃ K' ∈ t, F_set K').Finite :=
          t.finite_toSet.biUnion fun K' _ ↦ hF_fin K'
        rw [Set.ncard_union_eq hdisj_K (hF_fin K) ht_fin, ih]
    calc (∑ K ∈ hsupp_fin.toFinset, (relDegOnePowerGenSet k K.1 ℓ Z).ncard)
        = ∑ K ∈ hsupp_fin.toFinset, (F_set K).ncard :=
            Finset.sum_congr rfl fun K _ ↦ (hF_card K).symm
      _ = (⋃ K ∈ hsupp_fin.toFinset, F_set K).ncard := hsum_eq hsupp_fin.toFinset
      _ ≤ R.ncard := Set.ncard_le_ncard hF_sub hR_fin
  rw [← Nat.cast_sum]
  exact_mod_cast hdisj_sum.trans hR_card

/-- Number of prime ideals of `𝓞 k` with absolute norm at most `X` is bounded by `C_id * X` for
`X ≥ 1`. -/
private lemma exists_ncard_heightOneSpectrum_absNorm_le (k : Type*) [Field k] [NumberField k] :
    ∃ C_id > (0 : ℝ), ∀ {X : ℝ}, 1 ≤ X →
      (({p : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm p.asIdeal : ℝ) ≤ X}).ncard : ℝ) ≤
        C_id * X := by
  obtain ⟨B⟩ := TauCeti.idealCount_linearBounds k
  refine ⟨B.upper, B.upper_pos, fun {X} hX1 ↦ ?_⟩
  have hfin : {I : (Ideal (𝓞 k))⁰ | (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ X}.Finite :=
    TauCeti.finite_setOf_absNorm_real_le k X
  have : Finite {I : (Ideal (𝓞 k))⁰ // (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ X} :=
    hfin.to_subtype
  let f : {p : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm p.asIdeal : ℝ) ≤ X} →
      {I : (Ideal (𝓞 k))⁰ // (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ X} :=
    fun p ↦ ⟨⟨p.1.asIdeal, mem_nonZeroDivisors_of_ne_zero p.1.ne_bot⟩, p.2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    exact congrArg (fun x ↦ (x.1 : Ideal (𝓞 k))) hab
  have hle_nat : Nat.card {p : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm p.asIdeal : ℝ) ≤ X} ≤
      Nat.card {I : (Ideal (𝓞 k))⁰ // (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ X} :=
    Nat.card_le_card_of_injective f hf_inj
  have hPfin : ({p : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm p.asIdeal : ℝ) ≤ X}).Finite :=
    hfin.preimage (f := fun p : HeightOneSpectrum (𝓞 k) ↦
      (⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩ : (Ideal (𝓞 k))⁰))
      fun a _ b _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hncard_eq : ({p : HeightOneSpectrum (𝓞 k) | (Ideal.absNorm p.asIdeal : ℝ) ≤ X}).ncard =
      Nat.card {p : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm p.asIdeal : ℝ) ≤ X} := by
    let _ : Fintype {p : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm p.asIdeal : ℝ) ≤ X} :=
      hPfin.fintype
    rw [Set.ncard_eq_toFinset_card _ hPfin, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, hPfin.mem_toFinset.mp p.2⟩
        invFun := fun p ↦ ⟨p.1, hPfin.mem_toFinset.mpr p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hncard_eq]
  have hcast :
      (Nat.card {p : HeightOneSpectrum (𝓞 k) // (Ideal.absNorm p.asIdeal : ℝ) ≤ X} : ℝ) ≤
        (Nat.card {I : (Ideal (𝓞 k))⁰ // (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ X} : ℝ) := by
    exact_mod_cast hle_nat
  exact hcast.trans (B.card_le X hX1)

/-- **Lemma 4.1 (`\label{letaBound}`)**: For every base number field `k`, ambient field `Ω / k`,
degree `d ≥ 1`, exponent `ℓ ≥ 1`, and `ε > 0`, there exists a constant `C > 0` depending only on
`k, d, ℓ, ε` such that for every subfamily `𝒮 ⊆ NumberField.extFamily k Ω d` and every `Z ≥ 1`,
$$\sum_{K \in \mathcal{S}} |S_\ell(K, Z)| \le C \, Z^{d - 1 + 2 / \ell + \varepsilon}.$$
-/
theorem exists_sum_ncard_relDegOnePowerGenSet_le (k Ω : Type*) [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (𝒮 : Set {F : IntermediateField k Ω // FiniteDimensional k F}),
      𝒮 ⊆ NumberField.extFamily k Ω d →
      ∀ {Z : ℝ}, 1 ≤ Z →
        (∑ᶠ K ∈ 𝒮, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) ≤
          C * Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε) := by
  classical
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let δ : ℝ := ε / (2 * (d : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C_rep, -, C_frac, -, hC_frac, hfrac⟩ := exists_coprime_fin_classNumber_div_mulHeight₁_le k
  obtain ⟨C_id, hC_id, hprime_cnt⟩ := exists_ncard_heightOneSpectrum_absNorm_le k
  obtain ⟨C_u, hC_u, hunit⟩ := exists_ncard_units_mul_mulHeight₁_le_bound k hδ
  obtain ⟨C_int, hC_int, hint⟩ := exists_ncard_ringOfIntegers_mulHeight₁_le_bound k hδ
  let c_ht : ℝ := (2 : ℝ) ^ (d * Module.finrank ℚ k)
  have hc_ht1 : 1 ≤ c_ht := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let c_f : ℝ := max 1 (C_frac * c_ht)
  have hc_f1 : 1 ≤ c_f := le_max_left 1 _
  have hc_f0 : 0 < c_f := lt_of_lt_of_le zero_lt_one hc_f1
  let K_den : ℝ := ((ℓ + 1 : ℕ) : ℝ) * (NumberField.classNumber k : ℝ) * C_u * c_f ^ δ
  have hKden_pos : 0 < K_den := by
    have hcl : 0 < (NumberField.classNumber k : ℝ) :=
      Nat.cast_pos.mpr (NumberField.classNumber_pos k)
    positivity
  let K_mid : ℝ := C_int * c_f ^ (1 + δ) * K_den + 1
  have hKmid_pos : 0 < K_mid := by positivity
  let C : ℝ := (d : ℝ) * C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun 𝒮 h𝒮 {Z} hZ1 ↦ ?_⟩
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
  let X_ht : ℝ := c_ht * Z
  have hX1 : 1 ≤ X_ht := one_le_mul_of_one_le_of_one_le hc_ht1 hZ1
  let X_f : ℝ := c_f * Z
  have hXf1 : 1 ≤ X_f := one_le_mul_of_one_le_of_one_le hc_f1 hZ1
  let Y : ℝ := Z ^ (1 / (ℓ : ℝ))
  have hY1 : 1 ≤ Y := Real.one_le_rpow hZ1 (by positivity)
  let P_Y : Set (HeightOneSpectrum (𝓞 k)) := {p | (Ideal.absNorm p.asIdeal : ℝ) ≤ Y}
  have hPY_fin : P_Y.Finite := by
    refine (TauCeti.finite_setOf_absNorm_real_le k Y).preimage
      (f := fun p : HeightOneSpectrum (𝓞 k) ↦
        (⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩ : (Ideal (𝓞 k))⁰)) ?_
    intro a _ b _ h
    exact HeightOneSpectrum.ext (congrArg Subtype.val h)
  let A₀ (p₁ p₂ : HeightOneSpectrum (𝓞 k)) : Set k :=
    {a : k | Height.mulHeight₁ a ≤ X_ht ∧
      FractionalIdeal.spanSingleton (𝓞 k)⁰ a =
        ((p₁.asIdeal : FractionalIdeal (𝓞 k)⁰ k) *
          (p₂.asIdeal : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ}
  let T_num : Set (𝓞 k) := {t : 𝓞 k | Height.mulHeight₁ (t : k) ≤ X_f}
  let T_den (p₂ : HeightOneSpectrum (𝓞 k)) : Set (𝓞 k) :=
    {t' : 𝓞 k | t' ≠ 0 ∧ Height.mulHeight₁ (t' : k) ≤ X_f ∧
      ∃ (j : Fin (ℓ + 1)) (i : Fin (NumberField.classNumber k)),
        Ideal.span {t'} = p₂.asIdeal ^ j.1 * C_rep i}
  let A_mid (p₂ : HeightOneSpectrum (𝓞 k)) : Set k :=
    (fun q : 𝓞 k × 𝓞 k ↦ (q.1 : k) / (q.2 : k)) '' (T_num ×ˢ T_den p₂) ∪ {0}
  have hA₀_fin : ∀ p₁ p₂, (A₀ p₁ p₂).Finite := fun p₁ p₂ ↦
    (NumberField.finite_setOfPred_mulHeight₁_le k X_ht).subset fun _ h ↦ h.1
  have hTnum_fin : T_num.Finite :=
    (NumberField.finite_setOfPred_mulHeight₁_le k X_f).preimage fun _ _ _ _ h ↦ RingOfIntegers.ext h
  have hTden_fin : ∀ p₂, (T_den p₂).Finite := fun p₂ ↦
    hTnum_fin.subset fun _ h ↦ h.2.1
  have hAmid_fin : ∀ p₂, (A_mid p₂).Finite := fun p₂ ↦
    ((hTnum_fin.prod (hTden_fin p₂)).image _).union (Set.finite_singleton 0)
  let mkPoly : k × (Fin (d - 1) → k) → k[X] := fun p ↦
    (Polynomial.X : k[X]) ^ d + Polynomial.C p.1 +
      ∑ i : Fin (d - 1), Polynomial.monomial (i.1 + 1) (p.2 i)
  let F_pair (p₁ p₂ : HeightOneSpectrum (𝓞 k)) : Set k[X] :=
    mkPoly '' (A₀ p₁ p₂ ×ˢ Set.pi Set.univ (fun _ : Fin (d - 1) ↦ A_mid p₂))
  have hF_pair_fin : ∀ p₁ p₂, (F_pair p₁ p₂).Finite := fun p₁ p₂ ↦
    ((hA₀_fin p₁ p₂).prod (Set.Finite.pi fun _ ↦ hAmid_fin p₂)).image mkPoly
  let P_total : Set k[X] := ⋃ p₂ ∈ hPY_fin.toFinset, ⋃ p₁ ∈ hPY_fin.toFinset, F_pair p₁ p₂
  have hPtotal_fin : P_total.Finite :=
    hPY_fin.toFinset.finite_toSet.biUnion fun p₂ _ ↦
      hPY_fin.toFinset.finite_toSet.biUnion fun p₁ _ ↦ hF_pair_fin p₁ p₂
  have hmkPoly_deg : ∀ (a₀ : k) (a : Fin (d - 1) → k),
      (mkPoly (a₀, a)).Monic ∧ (mkPoly (a₀, a)).natDegree = d := by
    intro a₀ a
    have hlow : (Polynomial.C a₀ + ∑ i : Fin (d - 1), Polynomial.monomial (i.1 + 1) (a i)).degree <
        ((Polynomial.X : k[X]) ^ d).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd)
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (d : WithBot ℕ) from
          WithBot.bot_lt_coe d)).mpr fun i _ ↦ ?_
        have hi_lt : i.1 + 1 < d := by have hi := i.2; omega
        exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.mpr hi_lt)
    have heq : mkPoly (a₀, a) =
        (Polynomial.X : k[X]) ^ d +
          (Polynomial.C a₀ + ∑ i : Fin (d - 1), Polynomial.monomial (i.1 + 1) (a i)) := by
      simp [mkPoly, add_assoc]
    exact ⟨heq ▸ (Polynomial.monic_X_pow d).add_of_left hlow,
      by rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt hlow, Polynomial.natDegree_X_pow]⟩
  have hPtotal_deg : ∀ f ∈ P_total, f.Monic ∧ f.natDegree = d := by
    intro f hf
    obtain ⟨p₂, _, p₁, _, a₀, a, _, rfl⟩ := by simpa [P_total, F_pair] using hf
    exact hmkPoly_deg a₀ a
  have hmap : ∀ K ∈ 𝒮, ∀ α ∈ relDegOnePowerGenSet k K.1 ℓ Z, minpoly k α ∈ P_total := by
    intro K hKS α hα
    obtain ⟨hht, 𝔓₁, h𝔓₁, 𝔓₂, h𝔓₂, hne, hspan⟩ := (mem_relDegOnePowerGenSet_iff).mp hα
    have hprops := minpoly_properties_of_relDegOne_pow hℓ h𝔓₁ h𝔓₂ hne hspan
    have hKdeg : Module.finrank k K.1 = d := NumberField.mem_extFamily_iff.mp (h𝒮 hKS)
    let p₁ : HeightOneSpectrum (𝓞 k) :=
      ⟨𝔓₁.asIdeal.under (𝓞 k), Ideal.IsPrime.under (𝓞 k) 𝔓₁.asIdeal,
        mt Ideal.eq_bot_of_under_eq_bot 𝔓₁.ne_bot⟩
    let p₂ : HeightOneSpectrum (𝓞 k) :=
      ⟨𝔓₂.asIdeal.under (𝓞 k), Ideal.IsPrime.under (𝓞 k) 𝔓₂.asIdeal,
        mt Ideal.eq_bot_of_under_eq_bot 𝔓₂.ne_bot⟩
    have hnorms := absNorm_under_pow_le_mulHeight₁ h𝔓₁ h𝔓₂ hne hspan
    have hp1Y : p₁ ∈ hPY_fin.toFinset := by
      rw [hPY_fin.mem_toFinset]
      have hpow : (Ideal.absNorm p₁.asIdeal : ℝ) ^ (ℓ : ℝ) ≤ Z := by
        rw [Real.rpow_natCast]; exact hnorms.1.trans hht
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow
        (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hℓpos.ne', Real.rpow_one] at h1
    have hp2Y : p₂ ∈ hPY_fin.toFinset := by
      rw [hPY_fin.mem_toFinset]
      have hpow : (Ideal.absNorm p₂.asIdeal : ℝ) ^ (ℓ : ℝ) ≤ Z := by
        rw [Real.rpow_natCast]; exact hnorms.2.trans hht
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow
        (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hℓpos.ne', Real.rpow_one] at h1
    refine Set.mem_biUnion hp2Y (Set.mem_biUnion hp1Y ?_)
    refine ⟨((minpoly k α).coeff 0, fun i : Fin (d - 1) ↦ (minpoly k α).coeff (i.1 + 1)), ?_, ?_⟩
    · refine ⟨⟨?_, hprops.2.2.2.1⟩, fun i _ ↦ ?_⟩
      · have h0 := hprops.2.2.1 0
        rw [hKdeg] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left hht (by positivity))
      · set ai : k := (minpoly k α).coeff (i.1 + 1)
        rcases eq_or_ne ai 0 with hai0 | hai0
        · exact Or.inr hai0
        · left
          obtain ⟨t, t', idx, -, ht'0, hdiv, ht_ht, ht'_ht, -, hspan_t'⟩ := hfrac hai0
          have hai_ht : Height.mulHeight₁ ai ≤ X_ht := by
            have hi := hprops.2.2.1 (i.1 + 1)
            rw [hKdeg] at hi
            exact hi.trans (mul_le_mul_of_nonneg_left hht (by positivity))
          have hCf_le : C_frac * X_ht ≤ X_f := by
            change C_frac * (c_ht * Z) ≤ max 1 (C_frac * c_ht) * Z
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hZpos.le
          obtain ⟨j, hj⟩ := eq_prime_pow_of_prime_pow_le p₂ ℓ (hprops.2.2.2.2.2 (i.1 + 1))
          refine ⟨(t, t'), ⟨?_, ht'0, ?_, j, idx, ?_⟩, hdiv.symm⟩
          · exact ht_ht.trans ((mul_le_mul_of_nonneg_left hai_ht hC_frac.le).trans hCf_le)
          · exact ht'_ht.trans ((mul_le_mul_of_nonneg_left hai_ht hC_frac.le).trans hCf_le)
          · rw [hspan_t', hj]
    · have hmon : (minpoly k α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
      have hdeg : (minpoly k α).natDegree = d := hprops.2.1.trans hKdeg
      ext n
      simp only [mkPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [show (0 : ℕ) ≠ d by omega]
      · by_cases hnd : n < d
        · have hidx : n - 1 < d - 1 := by omega
          have hsum : ∑ i : Fin (d - 1),
              (if i.1 + 1 = n then (minpoly k α).coeff (i.1 + 1) else 0) =
              (minpoly k α).coeff n := by
            rw [Finset.sum_eq_single ⟨n - 1, hidx⟩]
            · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
            · intro j _ hj
              have hne_j : j.1 + 1 ≠ n := by
                intro h
                exact hj (Fin.ext (show j.1 = n - 1 by omega))
              simp [hne_j]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [ne_of_lt hnd, hn0, hsum]
        · have hsum0 : ∑ i : Fin (d - 1),
              (if i.1 + 1 = n then (minpoly k α).coeff (i.1 + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 + 1 ≠ n by omega]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hnd) with rfl | hgt
          · rw [hsum0, add_zero]
            simp only [ite_true, hn0, ite_false, add_zero]
            rw [← hdeg, hmon.coeff_natDegree]
          · simp [hn0, hsum0, ne_of_gt hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
  have hAmid_bd : ∀ p₂ : HeightOneSpectrum (𝓞 k),
      ((A_mid p₂).ncard : ℝ) ≤ K_mid * Z ^ (1 + 2 * δ) := by
    intro p₂
    have hTnum_bd : (T_num.ncard : ℝ) ≤ C_int * c_f ^ (1 + δ) * Z ^ (1 + δ) := by
      have h := hint (zero_le_one.trans hXf1)
      have hmul : X_f ^ (1 + δ) = c_f ^ (1 + δ) * Z ^ (1 + δ) :=
        Real.mul_rpow hc_f0.le hZpos.le
      rw [hmul, ← mul_assoc] at h
      exact h
    have hTden_bd : ((T_den p₂).ncard : ℝ) ≤ K_den * Z ^ δ := by
      have h := ncard_denom_with_prime_pow_le hC_u hunit C_rep p₂ ℓ hXf1
      have hmul : X_f ^ δ = c_f ^ δ * Z ^ δ := Real.mul_rpow hc_f0.le hZpos.le
      rw [hmul] at h
      calc ((T_den p₂).ncard : ℝ)
          ≤ ((ℓ + 1 : ℕ) : ℝ) * (NumberField.classNumber k : ℝ) * (C_u * (c_f ^ δ * Z ^ δ)) := h
        _ = K_den * Z ^ δ := by simp only [K_den]; ring
    have hAmid_nat : (A_mid p₂).ncard ≤ T_num.ncard * (T_den p₂).ncard + 1 := by
      calc (A_mid p₂).ncard
          ≤ ((fun q : 𝓞 k × 𝓞 k ↦ (q.1 : k) / (q.2 : k)) '' (T_num ×ˢ T_den p₂)).ncard +
              ({(0 : k)} : Set k).ncard := Set.ncard_union_le _ _
        _ ≤ (T_num ×ˢ T_den p₂).ncard + 1 := by
            rw [Set.ncard_singleton]
            exact Nat.add_le_add_right (Set.ncard_image_le (hTnum_fin.prod (hTden_fin p₂))) 1
        _ = T_num.ncard * (T_den p₂).ncard + 1 := by rw [Set.ncard_prod]
    have h1le : (1 : ℝ) ≤ Z ^ (1 + 2 * δ) := Real.one_le_rpow hZ1 (by positivity)
    have hZprod : Z ^ (1 + δ) * Z ^ δ = Z ^ (1 + 2 * δ) := by
      rw [← Real.rpow_add hZpos]; congr 1; ring
    calc ((A_mid p₂).ncard : ℝ)
        ≤ (T_num.ncard : ℝ) * ((T_den p₂).ncard : ℝ) + 1 := by exact_mod_cast hAmid_nat
      _ ≤ (C_int * c_f ^ (1 + δ) * Z ^ (1 + δ)) * (K_den * Z ^ δ) + Z ^ (1 + 2 * δ) :=
          add_le_add (mul_le_mul hTnum_bd hTden_bd (Nat.cast_nonneg _) (by positivity)) h1le
      _ = (C_int * c_f ^ (1 + δ) * K_den) * (Z ^ (1 + δ) * Z ^ δ) + Z ^ (1 + 2 * δ) := by ring
      _ = K_mid * Z ^ (1 + 2 * δ) := by rw [hZprod]; simp only [K_mid]; ring
  have hPtotal_card :
      (P_total.ncard : ℝ) ≤
        C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1) *
          Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε) := by
    have hF_pair_card : ∀ p₁ p₂ : HeightOneSpectrum (𝓞 k),
        ((F_pair p₁ p₂).ncard : ℝ) ≤
          (C_u * c_ht ^ δ * Z ^ δ) * (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1) := by
      intro p₁ p₂
      have hprod_fin : (A₀ p₁ p₂ ×ˢ Set.pi Set.univ (fun _ : Fin (d - 1) ↦ A_mid p₂)).Finite :=
        (hA₀_fin p₁ p₂).prod (Set.Finite.pi fun _ ↦ hAmid_fin p₂)
      have himg_le : (F_pair p₁ p₂).ncard ≤ (A₀ p₁ p₂).ncard * (A_mid p₂).ncard ^ (d - 1) := by
        have hpi : (Set.pi Set.univ (fun _ : Fin (d - 1) ↦ A_mid p₂)).ncard =
            (A_mid p₂).ncard ^ (d - 1) := by
          have hfin_pi : (Set.pi Set.univ (fun _ : Fin (d - 1) ↦ A_mid p₂)).Finite :=
            Set.Finite.pi fun _ ↦ hAmid_fin p₂
          have hcard_eq : (Set.pi Set.univ (fun _ : Fin (d - 1) ↦ A_mid p₂)).ncard =
              Fintype.card (Fin (d - 1) → (hAmid_fin p₂).toFinset) := by
            rw [Set.ncard_eq_toFinset_card _ hfin_pi, ← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun f i ↦ ⟨f.1 i, (hAmid_fin p₂).mem_toFinset.mpr
                    ((hfin_pi.mem_toFinset.mp f.2) i trivial)⟩
                invFun := fun g ↦ ⟨fun i ↦ (g i).1, hfin_pi.mem_toFinset.mpr fun i _ ↦
                    (hAmid_fin p₂).mem_toFinset.mp (g i).2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
            Set.ncard_eq_toFinset_card (A_mid p₂) (hAmid_fin p₂)]
        exact (Set.ncard_image_le hprod_fin).trans (by rw [Set.ncard_prod, hpi])
      have hA₀_bd : ((A₀ p₁ p₂).ncard : ℝ) ≤ C_u * c_ht ^ δ * Z ^ δ := by
        have h := ncard_fixed_spanSingleton_le hC_u hunit
          (((p₁.asIdeal : FractionalIdeal (𝓞 k)⁰ k) *
            (p₂.asIdeal : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ) hX1
        have hmul : X_ht ^ δ = c_ht ^ δ * Z ^ δ :=
          Real.mul_rpow (zero_le_one.trans hc_ht1) hZpos.le
        rwa [hmul, ← mul_assoc] at h
      calc ((F_pair p₁ p₂).ncard : ℝ)
          ≤ ((A₀ p₁ p₂).ncard : ℝ) * ((A_mid p₂).ncard : ℝ) ^ (d - 1) := by exact_mod_cast himg_le
        _ ≤ (C_u * c_ht ^ δ * Z ^ δ) * (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1) :=
            mul_le_mul hA₀_bd (pow_le_pow_left₀ (Nat.cast_nonneg _) (hAmid_bd p₂) _)
              (by positivity) (by positivity)
    have hbiUnion_le : ∀ (s : Finset (HeightOneSpectrum (𝓞 k)))
        (f : HeightOneSpectrum (𝓞 k) → Set k[X]),
        (⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f x).ncard := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hcardY : (hPY_fin.toFinset.card : ℝ) ≤ C_id * Y := by
      rw [← Set.ncard_eq_toFinset_card P_Y hPY_fin]
      exact hprime_cnt hY1
    have hstep : (P_total.ncard : ℝ) ≤
        (C_id * Y) ^ 2 * ((C_u * c_ht ^ δ * Z ^ δ) *
          (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1)) := by
      have hnat : P_total.ncard ≤
          ∑ p₂ ∈ hPY_fin.toFinset, ∑ p₁ ∈ hPY_fin.toFinset, (F_pair p₁ p₂).ncard :=
        (hbiUnion_le hPY_fin.toFinset (fun p₂ ↦ ⋃ p₁ ∈ hPY_fin.toFinset, F_pair p₁ p₂)).trans
          (Finset.sum_le_sum fun p₂ _ ↦ hbiUnion_le hPY_fin.toFinset (fun p₁ ↦ F_pair p₁ p₂))
      have hreal : (P_total.ncard : ℝ) ≤
          ∑ p₂ ∈ hPY_fin.toFinset, ∑ p₁ ∈ hPY_fin.toFinset, ((F_pair p₁ p₂).ncard : ℝ) := by
        exact_mod_cast hnat
      calc (P_total.ncard : ℝ)
          ≤ ∑ _p₂ ∈ hPY_fin.toFinset, ∑ _p₁ ∈ hPY_fin.toFinset,
              ((C_u * c_ht ^ δ * Z ^ δ) * (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1)) :=
            hreal.trans (Finset.sum_le_sum fun p₂ _ ↦ Finset.sum_le_sum fun p₁ _ ↦
              hF_pair_card p₁ p₂)
        _ = (hPY_fin.toFinset.card : ℝ) ^ 2 *
              ((C_u * c_ht ^ δ * Z ^ δ) * (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1)) := by
            simp [Finset.sum_const, sq, mul_assoc]
        _ ≤ (C_id * Y) ^ 2 *
              ((C_u * c_ht ^ δ * Z ^ δ) * (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1)) := by
            gcongr
    have hYsq : Y ^ 2 = Z ^ (2 / (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hZpos.le]
      congr 1; ring
    have hZmid : (Z ^ (1 + 2 * δ)) ^ (d - 1) = Z ^ (((d - 1 : ℕ) : ℝ) * (1 + 2 * δ)) := by
      rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hZpos.le, mul_comm]
    have hexp_le :
        2 / (ℓ : ℝ) + δ + ((d - 1 : ℕ) : ℝ) * (1 + 2 * δ) ≤
          ((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      have h2d : (2 * ((d - 1 : ℕ) : ℝ) + 1) * δ ≤ ε := by
        rw [hcast]
        have hlt : (2 * ((d : ℝ) - 1) + 1) ≤ 2 * (d : ℝ) := by linarith
        calc (2 * ((d : ℝ) - 1) + 1) * (ε / (2 * (d : ℝ)))
            ≤ (2 * (d : ℝ)) * (ε / (2 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hlt (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      linarith
    calc (P_total.ncard : ℝ)
        ≤ (C_id * Y) ^ 2 * ((C_u * c_ht ^ δ * Z ^ δ) *
            (K_mid * Z ^ (1 + 2 * δ)) ^ (d - 1)) := hstep
      _ = C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1) *
            (Y ^ 2 * Z ^ δ * (Z ^ (1 + 2 * δ)) ^ (d - 1)) := by
          rw [mul_pow, mul_pow]; ring
      _ = C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1) *
            Z ^ (2 / (ℓ : ℝ) + δ + ((d - 1 : ℕ) : ℝ) * (1 + 2 * δ)) := by
          rw [hYsq, hZmid, ← Real.rpow_add hZpos, ← Real.rpow_add hZpos]
      _ ≤ C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1) *
            Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε) := by
          gcongr
  calc (∑ᶠ K ∈ 𝒮, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ))
      ≤ (d : ℝ) * (P_total.ncard : ℝ) :=
        ncard_sigma_relDegOnePowerGenSet_le_mul_ncard_minpoly hℓ Z 𝒮 h𝒮 P_total hPtotal_fin
          hPtotal_deg hmap
    _ ≤ (d : ℝ) * (C_id ^ 2 * (C_u * c_ht ^ δ) * K_mid ^ (d - 1) *
          Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left hPtotal_card (Nat.cast_nonneg d)
    _ = C * Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε) := by
        simp only [C]; ring

/-- Finite-sum form of Lemma 4.1 (`\label{letaBound}`) for any finite subfamily `s` of
`NumberField.extFamily k Ω d` (for example a dyadic discriminant window). -/
theorem exists_finset_sum_ncard_relDegOnePowerGenSet_le (k Ω : Type*) [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (s : Finset {F : IntermediateField k Ω // FiniteDimensional k F}),
      (s : Set {F : IntermediateField k Ω // FiniteDimensional k F}) ⊆ NumberField.extFamily k Ω d →
      ∀ {Z : ℝ}, 1 ≤ Z →
        (∑ K ∈ s, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) ≤
          C * Z ^ (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_ncard_relDegOnePowerGenSet_le k Ω hd hℓ hε
  refine ⟨C, hC, fun s hs {Z} hZ1 ↦ ?_⟩
  have hsum_eq :
      (∑ K ∈ s, ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ)) =
        ∑ᶠ K ∈ (s : Set {F : IntermediateField k Ω // FiniteDimensional k F}),
          ((relDegOnePowerGenSet k K.1 ℓ Z).ncard : ℝ) := by
    rw [finsum_mem_coe_finset]
  rw [hsum_eq]
  exact hbound (s : Set _) hs hZ1

end AverageBound

/-! ### 2. Concrete non-vacuity witness over $\mathbb{Q}$ -/

section Witnesses

/-- Non-vacuity witness for Lemma 4.7 and Lemma 4.1 on `k = K = ℚ`: for `d = 1`, `ℓ = 2`,
`α = 4 / 9`, `minpoly ℚ α = X - 4 / 9` satisfies all conclusions of Lemma 4.7, and the
`Finset`-sum average bound of Lemma 4.1 holds with positive constant on `extFamily ℚ ℚ 1`. -/
theorem rat_averageSBound_witness :
    Nontrivial ℚ ∧
      (minpoly ℚ (4 / 9 : ℚ)).natDegree = 1 ∧
      ∃ C > (0 : ℝ), ∀ {Z : ℝ}, 1 ≤ Z →
        (∑ K ∈ ({⟨⊥, inferInstance⟩} :
            Finset {F : IntermediateField ℚ ℚ // FiniteDimensional ℚ F}),
          ((relDegOnePowerGenSet ℚ K.1 2 Z).ncard : ℝ)) ≤ C * Z ^ ((1 : ℝ) + 1 / 2) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hmin : minpoly ℚ (4 / 9 : ℚ) = X - C (4 / 9 : ℚ) := minpoly.eq_X_sub_C' (4 / 9 : ℚ)
    rw [hmin, Polynomial.natDegree_X_sub_C]
  · obtain ⟨C, hC, hbd⟩ := exists_finset_sum_ncard_relDegOnePowerGenSet_le ℚ ℚ
      (d := 1) (ℓ := 2) le_rfl (by omega) (ε := (1 / 2 : ℝ)) (by norm_num)
    refine ⟨C, hC, fun {Z} hZ1 ↦ ?_⟩
    have hsub :
        (({⟨⊥, inferInstance⟩} :
            Finset {F : IntermediateField ℚ ℚ // FiniteDimensional ℚ F}) : Set _) ⊆
          NumberField.extFamily ℚ ℚ 1 := by
      intro K hK
      rw [Finset.mem_coe, Finset.mem_singleton] at hK
      rw [hK, NumberField.mem_extFamily_iff]
      exact IntermediateField.finrank_bot
    have h := hbd _ hsub hZ1
    have hexp : (((1 - 1 : ℕ) : ℝ) + 2 / ((2 : ℕ) : ℝ) + (1 / 2 : ℝ)) = (1 : ℝ) + 1 / 2 := by
      norm_num
    rwa [hexp] at h

/-- Intended-domain quadratic ($d = 2, \ell = 2$) witness on $\mathbb{Q}(i) \subseteq \mathbb{C}$
for Lemma 4.1 (`exists_sum_ncard_relDegOnePowerGenSet_le`): exhibits
$K \in \mathscr{F}_{\mathbb{Q}}^2(\mathbb{C})$ with $1 \le |S_2(K, 25)|$, strict positivity of the
`finsum` over $\mathscr{F}_{\mathbb{Q}}^2(\mathbb{C})$ at $Z = 25$, and the uniform average upper
bound of Lemma 4.1 at $\varepsilon = 1 / 2$. -/
theorem gaussianRationals_averageSBound_witness :
    Nontrivial ℚ ∧
      Nontrivial ℂ ∧
      ∃ K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F},
        K ∈ NumberField.extFamily ℚ ℂ 2 ∧
        1 ≤ (relDegOnePowerGenSet ℚ K.1 2 25).ncard ∧
        0 < (∑ᶠ L ∈ NumberField.extFamily ℚ ℂ 2,
          ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ)) ∧
        ∃ C > (0 : ℝ), ∀ {Z : ℝ}, 1 ≤ Z →
          (∑ᶠ L ∈ NumberField.extFamily ℚ ℂ 2,
            ((relDegOnePowerGenSet ℚ L.1 2 Z).ncard : ℝ)) ≤
            C * Z ^ ((2 : ℝ) + 1 / 2) := by
  classical
  obtain ⟨_, _, K, hK_ext, -, hS_ne, -⟩ := gaussianRationals_torsionPointwiseBound_witness
  have hS_fin : (relDegOnePowerGenSet ℚ K.1 2 25).Finite :=
    finite_relDegOnePowerGenSet ℚ K.1 2 25
  have h1_le : 1 ≤ (relDegOnePowerGenSet ℚ K.1 2 25).ncard :=
    (Set.ncard_pos hS_fin).mpr hS_ne
  let supp : Set {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} :=
    {L ∈ NumberField.extFamily ℚ ℂ 2 | (relDegOnePowerGenSet ℚ L.1 2 25).Nonempty}
  have hsupp_fin : supp.Finite :=
    finite_support_relDegOnePowerGenSet (k := ℚ) (Ω := ℂ) (d := 2) (by omega : 1 ≤ 2) 25
  have hfinsum_eq :
      (∑ᶠ L ∈ NumberField.extFamily ℚ ℂ 2,
        ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ)) =
      ∑ L ∈ hsupp_fin.toFinset, ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ) := by
    refine finsum_mem_eq_sum_of_inter_support_eq
      (fun L : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} ↦
        ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ)) ?_
    ext L
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Nat.cast_eq_zero,
      Finset.mem_coe, hsupp_fin.mem_toFinset, supp, Set.mem_ofPred_eq]
    have hpos : (relDegOnePowerGenSet ℚ L.1 2 25).ncard ≠ 0 ↔
        (relDegOnePowerGenSet ℚ L.1 2 25).Nonempty := by
      rw [← Nat.pos_iff_ne_zero]
      exact Set.ncard_pos (finite_relDegOnePowerGenSet ℚ L.1 2 25)
    tauto
  have hsum_pos :
      0 < (∑ᶠ L ∈ NumberField.extFamily ℚ ℂ 2,
        ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ)) := by
    rw [hfinsum_eq]
    have hK_mem : K ∈ hsupp_fin.toFinset := hsupp_fin.mem_toFinset.mpr ⟨hK_ext, hS_ne⟩
    have hsingle : ((relDegOnePowerGenSet ℚ K.1 2 25).ncard : ℝ) ≤
        ∑ L ∈ hsupp_fin.toFinset, ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ) :=
      Finset.single_le_sum (f := fun L : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} ↦
        ((relDegOnePowerGenSet ℚ L.1 2 25).ncard : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hK_mem
    have hposK : (0 : ℝ) < ((relDegOnePowerGenSet ℚ K.1 2 25).ncard : ℝ) :=
      Nat.cast_pos.mpr h1_le
    linarith
  obtain ⟨C, hC, hbd⟩ := exists_sum_ncard_relDegOnePowerGenSet_le ℚ ℂ
    (d := 2) (ℓ := 2) (by omega) (by omega) (ε := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨inferInstance, inferInstance, K, hK_ext, h1_le, hsum_pos, C, hC, fun {Z} hZ1 ↦ ?_⟩
  have h := hbd (NumberField.extFamily ℚ ℂ 2) Set.Subset.rfl hZ1
  have hexp : (((2 - 1 : ℕ) : ℝ) + 2 / ((2 : ℕ) : ℝ) + (1 / 2 : ℝ)) = (2 : ℝ) + 1 / 2 := by
    norm_num
  rwa [hexp] at h

end Witnesses

end Papers.arxiv_2309_07204
