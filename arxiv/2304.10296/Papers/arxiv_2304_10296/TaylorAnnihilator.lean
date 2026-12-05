module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.TripleMassey
public import Papers.arxiv_2304_10296.PoincareDualizationBaseChange

/-!
# Kraines Indeterminacy, Taylor's Annihilator, and Poincaré Duality Pairing

This module formalizes the first half of Section 3.3 of Aleksandar Milivojevic, *On the behavior of
Massey products under field extension* (`arXiv:2304.10296`):

1. **Kraines indeterminacy (`tripleMasseyCocycle_sub_eq_indeterminacy`)**:
   any two triple Massey defining systems for `(z₁, z₂, z₃)` yield triple Massey cocycles
   whose difference in cohomology lies in `z₁ · H^{p₂+p₃-1}(B) + H^{p₁+p₂-1}(B) · z₃`.
2. **Milivojevic–Stelzig–Zoller invariance (`poincareDualization_tripleMasseyTrivial_iff`)**:
   a triple Massey product `⟨z₁, z₂, z₃⟩` on a CDGA `A` is trivial if and only if
   `⟨inl(z₁), inl(z₂), inl(z₃)⟩` is trivial on the Poincaré dualization `P_n^K(A)`
   (`Milivojevic–Stelzig–Zoller`, Proposition 3.10).
3. **Taylor's ideal `𝒥_{z₁, z₃}` and annihilator `𝒜_{z₁, z₃}` (`taylorIdeal`,
   `taylorAnnihilator`)**:
   following Lawrence R. Taylor, *Controlling indeterminacy in Massey triple products*
   (`Geom. Dedicata` 148, 2010), for `z₀ ∈ 𝒜_{z₁, z₃}` the product `z₀ ⟨z₁, z₂, z₃⟩` is a
   single cohomology class (`taylor_annihilator_kills_indeterminacy`).
4. **Poincaré duality pairing witness (`exists_taylor_pairing_witness`)**:
   when `⟨z₁, z₂, z₃⟩` is non-trivial on a connected CDGA `A`, there exists a homogeneous class
   `t ∈ 𝒜_{z₁, z₃}` in `H^{n - r}(P_n^K(A))` such that `t · inl(⟨z₁, z₂, z₃⟩) = [ω_A]` is the
   non-zero volume class of `P_n^K(A)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2304_10296

section IndeterminacyAnnihilator

/-- Sign `(-1)^k` cast into a commutative ring `R`. -/
noncomputable def signR (R : Type*) [CommRing R] (k : ℤ) : R :=
  ((k.negOnePow : ℤ) : R)

lemma signR_def (R : Type*) [CommRing R] (k : ℤ) :
    signR R k = ((k.negOnePow : ℤ) : R) := rfl

lemma signR_sq (R : Type*) [CommRing R] (k : ℤ) :
    signR R k * signR R k = 1 := by
  dsimp [signR]
  have h : k.negOnePow * k.negOnePow = 1 := by simp
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h
  rw [Units.val_mul, Units.val_one] at hc
  exact_mod_cast hc

lemma signR_pred_mul (R : Type*) [CommRing R] (k : ℤ) :
    signR R (k - 1) * signR R k = -1 := by
  dsimp [signR]
  have h : (k - 1).negOnePow * k.negOnePow = -1 := by
    have hk : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk, Int.negOnePow_add, Int.negOnePow_one]
    simp
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h
  rw [Units.val_mul, Units.val_neg, Units.val_one] at hc
  exact_mod_cast hc

lemma signR_mul_pred (R : Type*) [CommRing R] (k : ℤ) :
    signR R k * signR R (k - 1) = -1 :=
  (mul_comm (signR R k) (signR R (k - 1))).trans (signR_pred_mul R k)

lemma signR_triple_shift (R : Type*) [CommRing R] (p₁ p₂ : ℤ) :
    signR R (p₁ + p₂ - 1) * signR R p₁ = -signR R p₂ := by
  dsimp [signR]
  have h1 : (p₁ + p₂ - 1).negOnePow * p₁.negOnePow = -p₂.negOnePow := by
    have hp : p₁ + p₂ = (p₁ + p₂ - 1) + 1 := by omega
    have h1' : (1 : ℤ).negOnePow = -1 := by decide
    have hadd : (p₁ + p₂).negOnePow = (p₁ + p₂ - 1).negOnePow * (-1) := by
      conv_lhs => rw [hp, Int.negOnePow_add, h1']
    have hmul : (p₁ + p₂).negOnePow * p₁.negOnePow = p₂.negOnePow := by
      rw [Int.negOnePow_add, mul_comm p₁.negOnePow p₂.negOnePow, mul_assoc]
      simp
    have hneg : (p₁ + p₂ - 1).negOnePow * (-1) * (-1) = (p₁ + p₂ - 1).negOnePow := by
      rw [mul_assoc]; simp
    calc
      (p₁ + p₂ - 1).negOnePow * p₁.negOnePow
        = ((p₁ + p₂ - 1).negOnePow * (-1) * (-1)) * p₁.negOnePow := by rw [hneg]
      _ = -(((p₁ + p₂ - 1).negOnePow * (-1)) * p₁.negOnePow) := by rw [mul_neg_one, neg_mul]
      _ = -((p₁ + p₂).negOnePow * p₁.negOnePow) := by rw [← hadd]
      _ = -p₂.negOnePow := by rw [hmul]
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h1
  rw [Units.val_mul, Units.val_neg] at hc
  push_cast at hc
  exact hc

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
  {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}

lemma negOnePow_smul_signR {M : Type*} [AddCommGroup M] [Module R M]
    (k : ℤ) (x : M) : k.negOnePow • x = signR R k • x := by
  rw [Units.smul_def]
  dsimp [signR]
  rw [Int.cast_smul_eq_zsmul R]

lemma negOnePow_cast_smul_signR {M : Type*} [AddCommGroup M] [Module R M]
    (k : ℤ) (x : M) : ((k.negOnePow : ℤ) : R) • x = signR R k • x :=
  rfl

lemma proj_range_of_eq (hB : TauCeti.IsDGAlgebra ℬ dB) (p : ℤ) {x : B} (hx : x ∈ ℬ p)
    (hrange : x ∈ LinearMap.range dB) :
    ∃ s : B, s ∈ ℬ (p - 1) ∧ x = dB s := by
  obtain ⟨β, hβ⟩ := hrange
  refine ⟨GradedRing.proj ℬ (p - 1) β, ?_, ?_⟩
  · rw [GradedRing.proj_apply]
    exact (DirectSum.decompose ℬ β (p - 1)).2
  · have hcomm : GradedRing.proj ℬ p (dB β) = dB (GradedRing.proj ℬ (p - 1) β) := by
      have := hB.isDGLeftModule.map_decompose (p - 1) β
      have hp : p - 1 + 1 = p := by omega
      rw [hp] at this
      simpa [GradedRing.proj_apply] using this.symm
    rw [← hcomm, hβ, GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hx]

lemma tripleMasseyCocycle_mem_cycles (hB : TauCeti.IsDGAlgebra ℬ dB)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hB.Cohomology} {a₁ a₂ a₃ u v : B}
    (hT : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v) :
    dB (hB.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v) = 0 := by
  rcases hT with ⟨ha₁_mem, _, _, hu_mem, _, ⟨da₁, _⟩, _, ⟨da₃, _⟩, hdu, hdv⟩
  rw [hB.tripleMasseyCocycle_def, map_add, map_smul, map_smul,
    hB.leibniz ha₁_mem, hB.leibniz hu_mem, da₁, da₃, zero_mul, zero_add, mul_zero, smul_zero,
    add_zero, hdu, hdv, negOnePow_smul_signR (R := R),
    negOnePow_cast_smul_signR, negOnePow_cast_smul_signR,
    negOnePow_cast_smul_signR, negOnePow_cast_smul_signR,
    mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul,
    signR_sq, one_mul, signR_triple_shift, neg_smul, mul_assoc, add_neg_cancel]

omit [GradedAlgebra ℬ] in
private lemma tripleMassey_coboundary_ring_id
    (sp1 sp2 sp1m sp2m sptr : R)
    (h_sq1 : sp1 * sp1 = 1) (h_sq2 : sp2 * sp2 = 1)
    (h_s_tr : sptr * sp1 = -sp2)
    (h_c1 : sp1 * (sp1m * sp2) = -sp2) (h_c2 : sp1 * sp2m = sptr)
    (h_c3 : sp1 * sp2 = -sptr) (h_c4 : (-sptr) * sp1m = -sp2)
    (a₁ a₁' a₂ a₂' a₃ a₃' u u' v v' s₁ s₂ s₃ : B) :
    (sp1 • (a₁ * v) + sptr • (u * a₃)) - (sp1 • (a₁' * v') + sptr • (u' * a₃')) -
      (a₁ * (sp1 • ((v - v') - sp2 • (s₂ * a₃ + sp2 • (a₂' * s₃)))) +
       (sptr • ((u - u') - sp1 • (s₁ * a₂ + sp1 • (a₁' * s₂)))) * a₃) =
    sp1 • ((a₁ - a₁') * v' + sp1m • (sp2 • (s₁ * (a₂' * a₃')))) +
      (sp1 • (a₁' * (a₂' * s₃)) + sptr • (u' * (a₃ - a₃'))) +
      (sp1 * sp2) • ((a₁ - a₁') * (s₂ * a₃') + sp1m • (s₁ * ((a₂ - a₂') * a₃'))) +
      sp1 • ((a₁ - a₁') * (a₂ * s₃) + sp1m • (sp2 • (s₁ * (a₂ * (a₃ - a₃'))))) -
      sp1 • ((a₁ - a₁') * ((a₂ - a₂') * s₃ + sp2m • (s₂ * (a₃ - a₃')))) := by
  have hv_expand :
      a₁ * (sp1 • ((v - v') - sp2 • (s₂ * a₃ + sp2 • (a₂' * s₃)))) =
        sp1 • (a₁ * v) - sp1 • (a₁ * v') -
          (sp1 * sp2) • (a₁ * (s₂ * a₃)) - sp1 • (a₁ * (a₂' * s₃)) := by
    rw [mul_smul_comm, mul_sub, mul_sub, mul_smul_comm, mul_add, mul_smul_comm,
      smul_sub, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_assoc, h_sq2, mul_one]
    abel
  have hu_expand :
      (sptr • ((u - u') - sp1 • (s₁ * a₂ + sp1 • (a₁' * s₂)))) * a₃ =
        sptr • (u * a₃) - sptr • (u' * a₃) +
          sp2 • (s₁ * (a₂ * a₃)) - sptr • (a₁' * (s₂ * a₃)) := by
    rw [smul_mul_assoc, sub_mul, sub_mul, smul_mul_assoc, add_mul, smul_mul_assoc,
      smul_sub, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_assoc sptr sp1 sp1, h_sq1, mul_one, h_s_tr, neg_smul, mul_assoc, mul_assoc]
    abel
  rw [hv_expand, hu_expand]
  simp only [mul_add, mul_sub, sub_mul, smul_add, smul_sub,
    mul_smul_comm, smul_smul, sub_add_eq_sub_sub,
    h_c1, h_c2, h_c3, h_c4, neg_smul]
  abel

/-- Any two triple Massey defining systems `(a₁, a₂, a₃, u, v)` and `(a₁', a₂', a₃', u', v')` for
the same cohomology classes `(z₁, z₂, z₃)` produce triple Massey cocycles whose cohomology classes
differ by an element of `z₁ * H^{p₂+p₃-1}(B) + H^{p₁+p₂-1}(B) * z₃` (Kraines's indeterminacy
formula). -/
theorem tripleMasseyCocycle_sub_eq_indeterminacy (hB : TauCeti.IsDGAlgebra ℬ dB)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hB.Cohomology}
    {a₁ a₂ a₃ u v a₁' a₂' a₃' u' v' : B}
    (hT : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v)
    (hT' : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁' a₂' a₃' u' v') :
    ∃ (c₁ c₃ : B) (_ : c₁ ∈ ℬ (p₂ + p₃ - 1)) (hdc₁ : dB c₁ = 0)
      (_ : c₃ ∈ ℬ (p₁ + p₂ - 1)) (hdc₃ : dB c₃ = 0),
      Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨hB.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v,
            hB.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hB hT)⟩ -
        Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨hB.tripleMasseyCocycle p₁ p₂ a₁' a₃' u' v',
            hB.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hB hT')⟩ =
        z₁ * Ideal.Quotient.mk hB.boundaries.asIdeal ⟨c₁, hB.mem_cycles.mpr hdc₁⟩ +
        Ideal.Quotient.mk hB.boundaries.asIdeal ⟨c₃, hB.mem_cycles.mpr hdc₃⟩ * z₃ := by
  rcases hT with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩
  rcases hT' with ⟨ha₁'_mem, ha₂'_mem, ha₃'_mem, hu'_mem, hv'_mem,
    ⟨da₁', cla₁'⟩, ⟨da₂', cla₂'⟩, ⟨da₃', cla₃'⟩, hdu', hdv'⟩
  have hdiff1 : a₁ - a₁' ∈ LinearMap.range dB := by
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        (⟨a₁, hB.mem_cycles.mpr da₁⟩ - ⟨a₁', hB.mem_cycles.mpr da₁'⟩) = 0 := by
      rw [map_sub (Ideal.Quotient.mk _), cla₁, cla₁', sub_self]
    rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries] at h0
  have hdiff2 : a₂ - a₂' ∈ LinearMap.range dB := by
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        (⟨a₂, hB.mem_cycles.mpr da₂⟩ - ⟨a₂', hB.mem_cycles.mpr da₂'⟩) = 0 := by
      rw [map_sub (Ideal.Quotient.mk _), cla₂, cla₂', sub_self]
    rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries] at h0
  have hdiff3 : a₃ - a₃' ∈ LinearMap.range dB := by
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        (⟨a₃, hB.mem_cycles.mpr da₃⟩ - ⟨a₃', hB.mem_cycles.mpr da₃'⟩) = 0 := by
      rw [map_sub (Ideal.Quotient.mk _), cla₃, cla₃', sub_self]
    rwa [hB.quotientMk_eq_zero_iff, hB.mem_boundaries] at h0
  obtain ⟨s₁, hs₁_mem, hs₁⟩ := proj_range_of_eq hB p₁ (sub_mem ha₁_mem ha₁'_mem) hdiff1
  obtain ⟨s₂, hs₂_mem, hs₂⟩ := proj_range_of_eq hB p₂ (sub_mem ha₂_mem ha₂'_mem) hdiff2
  obtain ⟨s₃, hs₃_mem, hs₃⟩ := proj_range_of_eq hB p₃ (sub_mem ha₃_mem ha₃'_mem) hdiff3
  let c₁ : B := signR R p₁ • ((v - v') - signR R p₂ • (s₂ * a₃ + signR R p₂ • (a₂' * s₃)))
  let c₃ : B :=
    signR R (p₁ + p₂ - 1) • ((u - u') - signR R p₁ • (s₁ * a₂ + signR R p₁ • (a₁' * s₂)))
  have hc₁_mem : c₁ ∈ ℬ (p₂ + p₃ - 1) := by
    refine Submodule.smul_mem _ _ (sub_mem (sub_mem hv_mem hv'_mem)
      (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_))))
    · have hp : p₂ - 1 + p₃ = p₂ + p₃ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded hs₂_mem ha₃_mem
    · have hp : p₂ + (p₃ - 1) = p₂ + p₃ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded ha₂'_mem hs₃_mem
  have hc₃_mem : c₃ ∈ ℬ (p₁ + p₂ - 1) := by
    refine Submodule.smul_mem _ _ (sub_mem (sub_mem hu_mem hu'_mem)
      (Submodule.smul_mem _ _ (add_mem ?_ (Submodule.smul_mem _ _ ?_))))
    · have hp : p₁ - 1 + p₂ = p₁ + p₂ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded hs₁_mem ha₂_mem
    · have hp : p₁ + (p₂ - 1) = p₁ + p₂ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded ha₁'_mem hs₂_mem
  have hdc₁ : dB c₁ = 0 := by
    dsimp [c₁]
    rw [map_smul, ← smul_zero (signR R p₁)]
    congr 1
    rw [map_sub, map_sub, hdv, hdv', negOnePow_cast_smul_signR, negOnePow_cast_smul_signR,
      map_smul, map_add, map_smul, hB.leibniz hs₂_mem, ← hs₂, da₃, mul_zero, smul_zero, add_zero,
      hB.leibniz ha₂'_mem, da₂', zero_mul, zero_add, ← hs₃, negOnePow_smul_signR (R := R),
      smul_add, smul_smul, signR_sq, one_smul, ← smul_add, ← smul_sub, sub_eq_zero]
    congr 1
    rw [sub_mul, mul_sub]
    abel
  have hdc₃ : dB c₃ = 0 := by
    dsimp [c₃]
    rw [map_smul, ← smul_zero (signR R (p₁ + p₂ - 1))]
    congr 1
    rw [map_sub, map_sub, hdu, hdu', negOnePow_cast_smul_signR, negOnePow_cast_smul_signR,
      map_smul, map_add, map_smul, hB.leibniz hs₁_mem, ← hs₁, da₂, mul_zero, smul_zero, add_zero,
      hB.leibniz ha₁'_mem, da₁', zero_mul, zero_add, ← hs₂, negOnePow_smul_signR (R := R),
      smul_add, smul_smul, signR_sq, one_smul, ← smul_add, ← smul_sub, sub_eq_zero]
    congr 1
    rw [sub_mul, mul_sub]
    abel
  refine ⟨c₁, c₃, hc₁_mem, hdc₁, hc₃_mem, hdc₃, ?_⟩
  have hmul1 : z₁ * Ideal.Quotient.mk hB.boundaries.asIdeal ⟨c₁, hB.mem_cycles.mpr hdc₁⟩ =
      Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨a₁ * c₁, hB.mem_cycles.mpr (by simp [hB.leibniz ha₁_mem, da₁, hdc₁])⟩ := by
    rw [← cla₁, ← map_mul]; rfl
  have hmul3 : Ideal.Quotient.mk hB.boundaries.asIdeal ⟨c₃, hB.mem_cycles.mpr hdc₃⟩ * z₃ =
      Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨c₃ * a₃, hB.mem_cycles.mpr (by simp [hB.leibniz hc₃_mem, hdc₃, da₃])⟩ := by
    rw [← cla₃, ← map_mul]; rfl
  rw [hmul1, hmul3, ← map_sub (Ideal.Quotient.mk _), ← map_add (Ideal.Quotient.mk _),
    Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, hB.mem_boundaries]
  have h1_id :
      dB (s₁ * v') =
        (a₁ - a₁') * v' + signR R (p₁ - 1) • (signR R p₂ • (s₁ * (a₂' * a₃'))) := by
    rw [hB.leibniz hs₁_mem, ← hs₁, hdv', mul_smul_comm,
      negOnePow_smul_signR (R := R), negOnePow_cast_smul_signR]
  have h2_id :
      dB (u' * s₃) =
        signR R p₁ • (a₁' * (a₂' * s₃)) +
          signR R (p₁ + p₂ - 1) • (u' * (a₃ - a₃')) := by
    rw [hB.leibniz hu'_mem, hdu', ← hs₃, smul_mul_assoc, mul_assoc,
      negOnePow_smul_signR (R := R), negOnePow_cast_smul_signR]
  have h3_id :
      dB (s₁ * (s₂ * a₃')) =
        (a₁ - a₁') * (s₂ * a₃') +
          signR R (p₁ - 1) • (s₁ * ((a₂ - a₂') * a₃')) := by
    rw [hB.leibniz hs₁_mem, ← hs₁, hB.leibniz hs₂_mem, ← hs₂, da₃', mul_zero, smul_zero, add_zero,
      negOnePow_smul_signR (R := R)]
  have h4_id :
      dB (s₁ * (a₂ * s₃)) =
        (a₁ - a₁') * (a₂ * s₃) +
          signR R (p₁ - 1) • (signR R p₂ • (s₁ * (a₂ * (a₃ - a₃')))) := by
    rw [hB.leibniz hs₁_mem, ← hs₁, hB.leibniz ha₂_mem, da₂, zero_mul, zero_add, ← hs₃,
      mul_smul_comm, negOnePow_smul_signR (R := R), negOnePow_smul_signR (R := R)]
  have h5_id :
      dB ((a₁ - a₁') * (s₂ * s₃)) =
        signR R p₁ •
          ((a₁ - a₁') * ((a₂ - a₂') * s₃ + signR R (p₂ - 1) • (s₂ * (a₃ - a₃')))) := by
    have hd_diff1 : dB (a₁ - a₁') = 0 := by rw [map_sub, da₁, da₁', sub_self]
    rw [hB.leibniz (sub_mem ha₁_mem ha₁'_mem), hd_diff1, zero_mul, zero_add,
      hB.leibniz hs₂_mem, ← hs₂, ← hs₃,
      negOnePow_smul_signR (R := R), negOnePow_smul_signR (R := R)]
  refine ⟨signR R p₁ • (s₁ * v') + u' * s₃ +
      (signR R p₁ * signR R p₂) • (s₁ * (s₂ * a₃')) +
      signR R p₁ • (s₁ * (a₂ * s₃)) - (a₁ - a₁') * (s₂ * s₃), ?_⟩
  rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    h1_id, h2_id, h3_id, h4_id, h5_id]
  have h_s1 : signR R p₁ * signR R (p₁ - 1) = -1 := signR_mul_pred R p₁
  have h_sq1 : signR R p₁ * signR R p₁ = 1 := signR_sq R p₁
  have h_sq2 : signR R p₂ * signR R p₂ = 1 := signR_sq R p₂
  have h_s_tr : signR R (p₁ + p₂ - 1) * signR R p₁ = -signR R p₂ :=
    signR_triple_shift R p₁ p₂
  have h_c1 : signR R p₁ * (signR R (p₁ - 1) * signR R p₂) = -signR R p₂ := by
    rw [← mul_assoc, h_s1, neg_one_mul]
  have h_c2 : signR R p₁ * signR R (p₂ - 1) = signR R (p₁ + p₂ - 1) := by
    have h2 : signR R (p₁ + p₂ - 1) * (signR R p₁ * signR R (p₂ - 1)) = 1 := by
      rw [← mul_assoc, h_s_tr, neg_mul, signR_mul_pred R p₂, neg_neg]
    calc
      signR R p₁ * signR R (p₂ - 1)
        = (signR R (p₁ + p₂ - 1) * signR R (p₁ + p₂ - 1)) * (signR R p₁ * signR R (p₂ - 1)) := by
          rw [signR_sq, one_mul]
      _ = signR R (p₁ + p₂ - 1) * (signR R (p₁ + p₂ - 1) * (signR R p₁ * signR R (p₂ - 1))) := by
          rw [mul_assoc]
      _ = signR R (p₁ + p₂ - 1) := by rw [h2, mul_one]
  have h_c3 : signR R p₁ * signR R p₂ = -signR R (p₁ + p₂ - 1) := by
    calc
      signR R p₁ * signR R p₂
        = signR R p₁ * -(-signR R p₂) := by ring
      _ = signR R p₁ * -(signR R (p₁ + p₂ - 1) * signR R p₁) := by rw [h_s_tr]
      _ = -(signR R p₁ * signR R p₁) * signR R (p₁ + p₂ - 1) := by ring
      _ = -signR R (p₁ + p₂ - 1) := by rw [h_sq1, neg_one_mul]
  have h_c4 : (-signR R (p₁ + p₂ - 1)) * signR R (p₁ - 1) = -signR R p₂ := by
    have h4 : signR R (p₁ + p₂ - 1) * signR R (p₁ - 1) =
        -(signR R (p₁ + p₂ - 1) * signR R p₁) * (signR R (p₁ - 1) * signR R (p₁ - 1)) := by
      calc
        signR R (p₁ + p₂ - 1) * signR R (p₁ - 1)
          = signR R (p₁ + p₂ - 1) * (-(signR R p₁ * signR R (p₁ - 1))) * signR R (p₁ - 1) := by
            rw [h_s1]; ring
        _ = -(signR R (p₁ + p₂ - 1) * signR R p₁) * (signR R (p₁ - 1) * signR R (p₁ - 1)) := by
            ring
    rw [neg_mul, h4, h_s_tr, signR_sq]; ring
  symm
  change (hB.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v - hB.tripleMasseyCocycle p₁ p₂ a₁' a₃' u' v') -
      (a₁ * c₁ + c₃ * a₃) = _
  simp only [TauCeti.IsDGAlgebra.tripleMasseyCocycle_def, negOnePow_cast_smul_signR]
  exact tripleMassey_coboundary_ring_id (signR R p₁) (signR R p₂)
    (signR R (p₁ - 1)) (signR R (p₂ - 1)) (signR R (p₁ + p₂ - 1))
    h_sq1 h_sq2 h_s_tr h_c1 h_c2 h_c3 h_c4 a₁ a₁' a₂ a₂' a₃ a₃' u u' v v' s₁ s₂ s₃

end IndeterminacyAnnihilator

section TaylorAndMSZ

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

/-- **Milivojevic–Stelzig–Zoller Proposition 3.10 (`arXiv:2304.10296`, Section 3.3)**:
a triple Massey product `⟨z₁, z₂, z₃⟩` on `A` is trivial if and only if
`⟨inl(z₁), inl(z₂), inl(z₃)⟩` is trivial on the `n`-th Poincaré dualization `P_n^K(A)`. -/
theorem poincareDualization_tripleMasseyTrivial_iff
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ)
    (p₁ p₂ p₃ : ℤ) (z₁ z₂ z₃ : hA.Cohomology) :
    hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] ↔
      (isDGAlgebra_poincareDualization hA n).IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃]
        ![(poincareDualizationInl hA n).cohomologyMap z₁,
          (poincareDualizationInl hA n).cohomologyMap z₂,
          (poincareDualizationInl hA n).cohomologyMap z₃] := by
  constructor
  · intro htriv
    have hmap := htriv.map (poincareDualizationInl hA n)
    have hvec : (fun i : Fin 3 ↦ (poincareDualizationInl hA n).cohomologyMap (![z₁, z₂, z₃] i)) =
        ![(poincareDualizationInl hA n).cohomologyMap z₁,
          (poincareDualizationInl hA n).cohomologyMap z₂,
          (poincareDualizationInl hA n).cohomologyMap z₃] := by
      ext i; fin_cases i <;> rfl
    rwa [hvec] at hmap
  · intro htrivP
    have hback := htrivP.map (poincareDualizationFst hA n)
    have hcomp (z : hA.Cohomology) :
        (poincareDualizationFst hA n).cohomologyMap
          ((poincareDualizationInl hA n).cohomologyMap z) = z := by
      have h1 := TauCeti.DGAlgHom.cohomologyMap_comp
        (poincareDualizationFst hA n) (poincareDualizationInl hA n)
      have h2 := DFunLike.congr_fun h1 z
      rw [poincareDualizationFst_comp_inl, TauCeti.DGAlgHom.cohomologyMap_id] at h2
      exact h2.symm
    have hvec : (fun i : Fin 3 ↦ (poincareDualizationFst hA n).cohomologyMap
        (![(poincareDualizationInl hA n).cohomologyMap z₁,
           (poincareDualizationInl hA n).cohomologyMap z₂,
           (poincareDualizationInl hA n).cohomologyMap z₃] i)) = ![z₁, z₂, z₃] := by
      ext i; fin_cases i <;> simp [hcomp]
    rwa [hvec] at hback

/-- Taylor's ideal `𝒥_{z₁, z₃} ⊂ H(B)` generated by `z₁` and `z₃` (`Taylor`, Notation 1.2;
`arXiv:2304.10296`, Section 3.3). -/
def taylorIdeal {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
    {dB : B →ₗ[K] B} (hB : TauCeti.IsDGAlgebra ℬ dB) (z₁ z₃ : hB.Cohomology) :
    Submodule K hB.Cohomology :=
  Submodule.span K { x : hB.Cohomology | ∃ u v : hB.Cohomology, x = z₁ * u + v * z₃ }

/-- Taylor's annihilator subspace `𝒜_{z₁, z₃} = { z₀ ∈ H(B) | z₀ z₁ = 0 ∧ z₀ z₃ = 0 }`
(`Taylor`, Notation 1.2; `arXiv:2304.10296`, Section 3.3). -/
def taylorAnnihilator {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
    {dB : B →ₗ[K] B} (hB : TauCeti.IsDGAlgebra ℬ dB) (z₁ z₃ : hB.Cohomology) :
    Submodule K hB.Cohomology where
  carrier := { z₀ : hB.Cohomology | z₀ * z₁ = 0 ∧ z₀ * z₃ = 0 }
  zero_mem' := ⟨zero_mul _, zero_mul _⟩
  add_mem' hx hy := ⟨by rw [add_mul, hx.1, hy.1, add_zero], by rw [add_mul, hx.2, hy.2, add_zero]⟩
  smul_mem' c x hx :=
    ⟨by rw [smul_mul_assoc, hx.1, smul_zero], by rw [smul_mul_assoc, hx.2, smul_zero]⟩

/-- **Taylor's indeterminacy annihilation (`Taylor`, Theorem 2.1; `arXiv:2304.10296`,
Section 3.3)**:
in a graded-commutative CDGA `B`, if `z₀ ∈ 𝒜_{z₁, z₃}` is homogeneous and `⟨z₁, z₂, z₃⟩` is
trivial, then `z₀ · c = 0` for every representative `c ∈ ⟨z₁, z₂, z₃⟩`. -/
theorem taylor_annihilator_kills_indeterminacy {B : Type*} [Ring B] [Algebra K B]
    {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ] {dB : B →ₗ[K] B}
    (hB : TauCeti.IsDGAlgebra ℬ dB) [TauCeti.IsGradedCommutative ℬ]
    {p₀ p₁ p₂ p₃ : ℤ} {z₀ z₁ z₂ z₃ : hB.Cohomology}
    (hz₀_mem : z₀ ∈ hB.cohomologyGrading p₀)
    (hz₀_ann : z₀ ∈ taylorAnnihilator hB z₁ z₃)
    {a₁ a₂ a₃ u v : B}
    (hT : hB.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v)
    (htriv : hB.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) :
    z₀ * Ideal.Quotient.mk hB.boundaries.asIdeal
      ⟨hB.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v,
        hB.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hB hT)⟩ = 0 := by
  rw [hB.isTripleMasseyTrivial_iff_exists] at htriv
  obtain ⟨a₁', a₂', a₃', u', v', hT', hcoc'⟩ := htriv
  obtain ⟨c₁, c₃, hc₁_mem, hdc₁, hc₃_mem, hdc₃, hsub⟩ :=
    tripleMasseyCocycle_sub_eq_indeterminacy hB hT hT'
  have hzero' : Ideal.Quotient.mk hB.boundaries.asIdeal
      ⟨hB.tripleMasseyCocycle p₁ p₂ a₁' a₃' u' v',
        hB.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hB hT')⟩ = 0 := by
    rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
    exact hcoc'
  rw [hzero', sub_zero] at hsub
  rw [hsub, mul_add, ← mul_assoc, hz₀_ann.1, zero_mul, zero_add]
  have hc₃_grad : Ideal.Quotient.mk hB.boundaries.asIdeal ⟨c₃, hB.mem_cycles.mpr hdc₃⟩ ∈
      hB.cohomologyGrading (p₁ + p₂ - 1) :=
    hB.mem_cohomologyGrading.mpr ⟨⟨c₃, hB.mem_cycles.mpr hdc₃⟩, hc₃_mem, rfl⟩
  have hcomm := TauCeti.IsGradedCommutative.mul_comm_koszul hz₀_mem hc₃_grad
  rw [← mul_assoc, hcomm, Units.smul_def, smul_mul_assoc,
    mul_assoc, hz₀_ann.2, mul_zero, smul_zero]

private lemma poincareDualizationInl_cohomologyMap_mk (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) {a : A} (ha : dA a = 0)
    (hda : poincareDualizationDiff hA n ⟨a, 0⟩ = 0) :
    (poincareDualizationInl hA n).cohomologyMap
        (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩) =
      Ideal.Quotient.mk (isDGAlgebra_poincareDualization hA n).boundaries.asIdeal
        ⟨⟨a, 0⟩, (isDGAlgebra_poincareDualization hA n).mem_cycles.mpr hda⟩ := by
  rw [TauCeti.DGAlgHom.cohomologyMap_mk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.DGAlgHom.cyclesMap_apply_coe, poincareDualizationInl_apply]

omit [GradedAlgebra 𝒜] in
private lemma directSum_of_apply_of_eq (n m₁ m₂ : ℤ) (hm : m₁ = m₂)
    (φ : 𝒜 (n - m₁) →ₗ[K] K) :
    DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) m₁ φ m₂ =
      φ.comp (LinearEquiv.ofEq (𝒜 (n - m₂)) (𝒜 (n - m₁)) (by rw [hm])).toLinearMap := by
  subst hm
  ext x
  simp

private lemma exists_dualDiff_right_annihilator (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (n r p : ℤ)
    (ψ : 𝒜 (n - r) →ₗ[K] K) {a : A} (ha_mem : a ∈ 𝒜 p)
    (hker : ∀ b : 𝒜 (n - (r + p)), dA b.1 = 0 → dualMulRight ⟨a, ha_mem⟩ ψ b = 0) :
    ∃ η_full : ⨁ k : ℤ, (𝒜 (n - k) →ₗ[K] K),
      shiftedDualDiff hA n η_full =
        dualActLeft (0 : A) 0 +
          dualActRight (DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) r ψ) a := by
  let d_sub : 𝒜 (n - (r + p)) →ₗ[K] 𝒜 (n - (r + p - 1)) :=
    { toFun := fun b ↦ ⟨dA b.1, by
        have hdeg := hA.map_mem b.2
        have hidx : n - (r + p) + 1 = n - (r + p - 1) := by omega
        rwa [hidx] at hdeg⟩
      map_add' := fun b₁ b₂ ↦ by ext; exact map_add dA b₁.1 b₂.1
      map_smul' := fun c b ↦ by ext; exact map_smul dA c b.1 }
  let f_sub : 𝒜 (n - (r + p)) →ₗ[K] K := dualMulRight ⟨a, ha_mem⟩ ψ
  have hker_le : LinearMap.ker d_sub ≤ LinearMap.ker f_sub := by
    intro b hb
    rw [LinearMap.mem_ker] at hb ⊢
    exact hker b (congrArg Subtype.val hb)
  let g : LinearMap.range d_sub →ₗ[K] K :=
    (LinearMap.ker d_sub).liftQ f_sub hker_le ∘ₗ
      (LinearMap.quotKerEquivRange d_sub).symm.toLinearMap
  have hg (b : 𝒜 (n - (r + p))) : g ⟨d_sub b, ⟨b, rfl⟩⟩ = f_sub b := by
    dsimp [g]
    have hq : (LinearMap.quotKerEquivRange d_sub).symm ⟨d_sub b, ⟨b, rfl⟩⟩ =
        Submodule.Quotient.mk b := by
      apply (LinearMap.quotKerEquivRange d_sub).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq, Submodule.liftQ_apply]
  obtain ⟨η_raw, hη_ext⟩ := LinearMap.exists_extend g
  let s_sign : K := (((r + p - 1 - 1).negOnePow : ℤ) : K)
  let η : 𝒜 (n - (r + p - 1)) →ₗ[K] K := s_sign • η_raw
  refine ⟨DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) (r + p - 1) η, ?_⟩
  rw [dualActLeft_zero_left, zero_add, shiftedDualDiff_of,
    show a = (⟨a, ha_mem⟩ : 𝒜 p).1 from rfl, dualActRight_of_of]
  have hdeg : r + p - 1 + 1 = r + p := by omega
  ext k b
  by_cases hk : k = r + p
  · subst hk
    rw [directSum_of_apply_of_eq n (r + p - 1 + 1) (r + p) hdeg, DirectSum.of_eq_same]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, dualDiffHom_apply]
    dsimp [η, s_sign]
    have hval1 : η_raw (d_sub b) = g ⟨d_sub b, ⟨b, rfl⟩⟩ :=
      LinearMap.congr_fun hη_ext ⟨d_sub b, ⟨b, rfl⟩⟩
    have hsq : (((r + p - 1 - 1).negOnePow : ℤ) : K) *
        (((r + p - 1 - 1).negOnePow : ℤ) : K) = 1 := signR_sq K (r + p - 1 - 1)
    calc
      (((r + p - 1 - 1).negOnePow : ℤ) : K) *
          ((((r + p - 1 - 1).negOnePow : ℤ) : K) * η_raw (d_sub b))
        = ((((r + p - 1 - 1).negOnePow : ℤ) : K) *
            (((r + p - 1 - 1).negOnePow : ℤ) : K)) * η_raw (d_sub b) := by ring
      _ = η_raw (d_sub b) := by rw [hsq, one_mul]
      _ = f_sub b := hval1.trans (hg b)
  · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hk]

/-- **Poincaré duality pairing witness on `P_n^K(A)` (`Taylor`, Proposition 5.1 & Theorem 5.2;
`arXiv:2304.10296`, Section 3.3)**:
if `⟨z₁, z₂, z₃⟩` is non-trivial on a non-trivial connected graded-commutative CDGA `A`, then
for any `n : ℤ` there exists a homogeneous class `t ∈ H^{n - (p₁ + p₂ + p₃ - 1)}(P_n^K(A))` in
`𝒜_{inl(z₁), inl(z₃)}` such that `t · inl([w]) = [ω_A]`, the volume class of `P_n^K(A)`. -/
theorem exists_taylor_pairing_witness [Nontrivial A] (hconn : IsConnectedGradedAlgebra 𝒜)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : hA.Cohomology}
    {a₁ a₂ a₃ u v : A}
    (hT : hA.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v)
    (hnot_triv : ¬ hA.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃]) :
    let m : ℤ := p₁ + p₂ + p₃ - 1
    ∃ t : (isDGAlgebra_poincareDualization hA n).Cohomology,
      t ∈ (isDGAlgebra_poincareDualization hA n).cohomologyGrading (n - m) ∧
      t ∈ taylorAnnihilator (isDGAlgebra_poincareDualization hA n)
        ((poincareDualizationInl hA n).cohomologyMap z₁)
        ((poincareDualizationInl hA n).cohomologyMap z₃) ∧
      t * (poincareDualizationInl hA n).cohomologyMap
        (Ideal.Quotient.mk hA.boundaries.asIdeal
          ⟨hA.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v,
            hA.mem_cycles.mpr (tripleMasseyCocycle_mem_cycles hA hT)⟩) =
        volumeClass hconn hA n := by
  intro m
  have hdw_cyc : dA (hA.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v) = 0 :=
    tripleMasseyCocycle_mem_cycles hA hT
  rcases hT with ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
    ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩
  let w : A := hA.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v
  have hw_mem : w ∈ 𝒜 m := by
    dsimp [w, m]
    rw [hA.tripleMasseyCocycle_def]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · have hp : p₁ + (p₂ + p₃ - 1) = p₁ + p₂ + p₃ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded ha₁_mem hv_mem
    · have hp : p₁ + p₂ - 1 + p₃ = p₁ + p₂ + p₃ - 1 := by omega
      rw [← hp]; exact SetLike.mul_mem_graded hu_mem ha₃_mem
  let B_m : Submodule K (𝒜 m) := (LinearMap.range dA).comap (𝒜 m).subtype
  let L_m : Submodule K (𝒜 m) :=
    { carrier := { x : 𝒜 m | ∃ v₀ : A, v₀ ∈ 𝒜 (p₂ + p₃ - 1) ∧ dA v₀ = 0 ∧ x.1 = a₁ * v₀ }
      zero_mem' := ⟨0, zero_mem _, map_zero dA, (mul_zero a₁).symm⟩
      add_mem' := by
        rintro x y ⟨v₁, hv₁, hdv₁, hx⟩ ⟨v₂, hv₂, hdv₂, hy⟩
        exact ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [map_add, hdv₁, hdv₂, add_zero],
          by change x.1 + y.1 = _; rw [hx, hy, mul_add]⟩
      smul_mem' := by
        rintro c x ⟨v₀, hv₀, hdv₀, hx⟩
        exact ⟨c • v₀, Submodule.smul_mem _ c hv₀, by rw [map_smul, hdv₀, smul_zero],
          by change c • x.1 = _; rw [hx, mul_smul_comm]⟩ }
  let R_m : Submodule K (𝒜 m) :=
    { carrier := { x : 𝒜 m | ∃ u₀ : A, u₀ ∈ 𝒜 (p₁ + p₂ - 1) ∧ dA u₀ = 0 ∧ x.1 = u₀ * a₃ }
      zero_mem' := ⟨0, zero_mem _, map_zero dA, (zero_mul a₃).symm⟩
      add_mem' := by
        rintro x y ⟨u₁, hu₁, hdu₁, hx⟩ ⟨u₂, hu₂, hdu₂, hy⟩
        exact ⟨u₁ + u₂, add_mem hu₁ hu₂, by rw [map_add, hdu₁, hdu₂, add_zero],
          by change x.1 + y.1 = _; rw [hx, hy, add_mul]⟩
      smul_mem' := by
        rintro c x ⟨u₀, hu₀, hdu₀, hx⟩
        exact ⟨c • u₀, Submodule.smul_mem _ c hu₀, by rw [map_smul, hdu₀, smul_zero],
          by change c • x.1 = _; rw [hx, smul_mul_assoc]⟩ }
  let M : Submodule K (𝒜 m) := B_m ⊔ L_m ⊔ R_m
  have hw_notMem : (⟨w, hw_mem⟩ : 𝒜 m) ∉ M := by
    intro hwM
    rw [Submodule.mem_sup] at hwM
    rcases hwM with ⟨y₁, hy₁, z_r, hz_r, hyz⟩
    rw [Submodule.mem_sup] at hy₁
    rcases hy₁ with ⟨z_b, hz_b, z_l, hz_l, hbl⟩
    obtain ⟨β, hβ⟩ := hz_b
    change dA β = z_b.1 at hβ
    obtain ⟨v₀, hv₀_mem, hdv₀, hzl_eq⟩ := hz_l
    obtain ⟨u₀, hu₀_mem, hdu₀, hzr_eq⟩ := hz_r
    have hw_eq : w = dA β + a₁ * v₀ + u₀ * a₃ := by
      have hval := congrArg Subtype.val hyz
      have hval1 := congrArg Subtype.val hbl
      change y₁.1 + z_r.1 = w at hval
      change z_b.1 + z_l.1 = y₁.1 at hval1
      rw [← hval, ← hval1, hβ, hzl_eq, hzr_eq]
    apply hnot_triv
    rw [hA.isTripleMasseyTrivial_iff_exists]
    let u' : A := u - ((p₁ + p₂ - 1).negOnePow : K) • u₀
    let v' : A := v - (p₁.negOnePow : K) • v₀
    refine ⟨a₁, a₂, a₃, u', v', ?_, ⟨β, ?_⟩⟩
    · refine ⟨ha₁_mem, ha₂_mem, ha₃_mem,
        sub_mem hu_mem (Submodule.smul_mem _ _ hu₀_mem),
        sub_mem hv_mem (Submodule.smul_mem _ _ hv₀_mem),
        ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, ?_, ?_⟩
      · dsimp [u']; rw [map_sub, map_smul, hdu₀, smul_zero, sub_zero, hdu]
      · dsimp [v']; rw [map_sub, map_smul, hdv₀, smul_zero, sub_zero, hdv]
    · rw [hA.tripleMasseyCocycle_def]
      dsimp [u', v']
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_sub,
        smul_smul, smul_smul]
      have hsq1 : (p₁.negOnePow : K) * (p₁.negOnePow : K) = 1 := signR_sq K p₁
      have hsq2 : ((p₁ + p₂ - 1).negOnePow : K) * ((p₁ + p₂ - 1).negOnePow : K) = 1 :=
        signR_sq K (p₁ + p₂ - 1)
      change dA β = (p₁.negOnePow : K) • (a₁ * v) -
          ((p₁.negOnePow : K) * (p₁.negOnePow : K)) • (a₁ * v₀) +
          (((p₁ + p₂ - 1).negOnePow : K) • (u * a₃) -
            (((p₁ + p₂ - 1).negOnePow : K) * ((p₁ + p₂ - 1).negOnePow : K)) • (u₀ * a₃))
      rw [hsq1, hsq2, one_smul, one_smul]
      have hw_def : (p₁.negOnePow : K) • (a₁ * v) + ((p₁ + p₂ - 1).negOnePow : K) • (u * a₃) = w :=
        (hA.tripleMasseyCocycle_def p₁ p₂ a₁ a₃ u v).symm
      symm
      calc
        (p₁.negOnePow : K) • (a₁ * v) - a₁ * v₀ +
            (((p₁ + p₂ - 1).negOnePow : K) • (u * a₃) - u₀ * a₃)
          = ((p₁.negOnePow : K) • (a₁ * v) + ((p₁ + p₂ - 1).negOnePow : K) • (u * a₃)) -
              a₁ * v₀ - u₀ * a₃ := by abel
        _ = w - a₁ * v₀ - u₀ * a₃ := by rw [hw_def]
        _ = dA β := by rw [hw_eq]; abel
  obtain ⟨ψ_m, hψ_ext, hψ_w⟩ :=
    LinearMap.exists_extend_of_notMem (0 : M →ₗ[K] K) hw_notMem (1 : K)
  have hψ_Bm : ∀ x ∈ B_m, ψ_m x = 0 := fun x hx ↦
    (LinearMap.congr_fun hψ_ext ⟨x, Submodule.mem_sup_left (Submodule.mem_sup_left hx)⟩)
  have hψ_Lm : ∀ x ∈ L_m, ψ_m x = 0 := fun x hx ↦
    (LinearMap.congr_fun hψ_ext ⟨x, Submodule.mem_sup_left (Submodule.mem_sup_right hx)⟩)
  have hψ_Rm : ∀ x ∈ R_m, ψ_m x = 0 := fun x hx ↦
    (LinearMap.congr_fun hψ_ext ⟨x, Submodule.mem_sup_right hx⟩)
  let r : ℤ := n - m
  have hnr : n - r = m := by omega
  let ψ : 𝒜 (n - r) →ₗ[K] K :=
    ψ_m.comp (LinearEquiv.ofEq (𝒜 (n - r)) (𝒜 m) (by rw [hnr])).toLinearMap
  let t_el : PoincareDualization 𝒜 n :=
    ⟨0, DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) r ψ⟩
  have ht_grad : t_el ∈ poincareDualizationGrading 𝒜 n r :=
    ⟨zero_mem _, fun k hk ↦ DirectSum.of_eq_of_ne _ _ _ hk⟩
  have hdt : poincareDualizationDiff hA n t_el = 0 := by
    apply PoincareDualization.ext
    · exact map_zero dA
    · change shiftedDualDiff hA n (DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) r ψ) = 0
      rw [shiftedDualDiff_of]
      ext k b
      by_cases hk : k = r + 1
      · subst hk
        rw [DirectSum.of_eq_same]
        rw [dualDiffHom_apply]
        dsimp [ψ, LinearEquiv.ofEq]
        have hdb_mem : dA b.1 ∈ 𝒜 m := by
          have hdeg := hA.map_mem b.2
          have hidx : n - (r + 1) + 1 = m := by omega
          rwa [hidx] at hdeg
        have h0 : ψ_m ⟨dA b.1, hdb_mem⟩ = 0 := hψ_Bm ⟨dA b.1, hdb_mem⟩ ⟨b.1, rfl⟩
        exact (congrArg ((((r - 1).negOnePow : ℤ) : K) * ·) h0).trans
          (mul_zero (((r - 1).negOnePow : ℤ) : K))
      · rw [DirectSum.of_eq_of_ne _ _ _ hk, DirectSum.zero_apply, LinearMap.zero_apply]
  let t : (isDGAlgebra_poincareDualization hA n).Cohomology :=
    Ideal.Quotient.mk (isDGAlgebra_poincareDualization hA n).boundaries.asIdeal
      ⟨t_el, (isDGAlgebra_poincareDualization hA n).mem_cycles.mpr hdt⟩
  refine ⟨t, (isDGAlgebra_poincareDualization hA n).mem_cohomologyGrading.mpr
      ⟨⟨t_el, (isDGAlgebra_poincareDualization hA n).mem_cycles.mpr hdt⟩, ht_grad, rfl⟩,
    ⟨?_, ?_⟩, ?_⟩
  · -- `t * inl(z₁) = 0`
    have hda1 : poincareDualizationDiff hA n ⟨a₁, 0⟩ = 0 :=
      PoincareDualization.ext da₁ (map_zero _)
    rw [← cla₁, poincareDualizationInl_cohomologyMap_mk hA n da₁ hda1]
    dsimp [t]
    rw [← map_mul, (isDGAlgebra_poincareDualization hA n).quotientMk_eq_zero_iff,
      (isDGAlgebra_poincareDualization hA n).mem_boundaries]
    obtain ⟨η_full, hη_full⟩ := exists_dualDiff_right_annihilator hA n r p₁ ψ ha₁_mem
      (fun b hdb0 ↦ by
        have hb_deg : b.1 ∈ 𝒜 (p₂ + p₃ - 1) := by
          have hidx : n - (r + p₁) = p₂ + p₃ - 1 := by omega
          exact hidx ▸ b.2
        have ha1b_mem : a₁ * b.1 ∈ 𝒜 m := by
          have hidx : p₁ + (p₂ + p₃ - 1) = m := by omega
          rw [← hidx]; exact SetLike.mul_mem_graded ha₁_mem hb_deg
        rw [dualMulRight_apply]
        dsimp [ψ, LinearEquiv.ofEq]
        exact hψ_Lm ⟨a₁ * b.1, ha1b_mem⟩ ⟨b.1, hb_deg, hdb0, rfl⟩)
    refine ⟨⟨0, η_full⟩, ?_⟩
    rw [MulMemClass.coe_mul]
    apply PoincareDualization.ext
    · dsimp [t_el]
      exact (map_zero dA).trans (zero_mul a₁).symm
    · exact hη_full
  · -- `t * inl(z₃) = 0`
    have hda3 : poincareDualizationDiff hA n ⟨a₃, 0⟩ = 0 :=
      PoincareDualization.ext da₃ (map_zero _)
    rw [← cla₃, poincareDualizationInl_cohomologyMap_mk hA n da₃ hda3]
    dsimp [t]
    rw [← map_mul, (isDGAlgebra_poincareDualization hA n).quotientMk_eq_zero_iff,
      (isDGAlgebra_poincareDualization hA n).mem_boundaries]
    obtain ⟨η_full, hη_full⟩ := exists_dualDiff_right_annihilator hA n r p₃ ψ ha₃_mem
      (fun b hdb0 ↦ by
        have hb_deg : b.1 ∈ 𝒜 (p₁ + p₂ - 1) := by
          have hidx : n - (r + p₃) = p₁ + p₂ - 1 := by omega
          exact hidx ▸ b.2
        have hcomm := TauCeti.IsGradedCommutative.mul_comm_koszul ha₃_mem hb_deg
        have hmul_comm : a₃ * b.1 = ((p₃ * (p₁ + p₂ - 1)).negOnePow : K) • (b.1 * a₃) := by
          rw [hcomm, Units.smul_def, Int.cast_smul_eq_zsmul K]
        rw [dualMulRight_apply]
        have hsub_eq : (⟨a₃ * b.1, by
            have hp : p₃ + (n - (r + p₃)) = n - r := by omega
            exact hp ▸ SetLike.mul_mem_graded ha₃_mem b.2⟩ : 𝒜 (n - r)) =
            ((p₃ * (p₁ + p₂ - 1)).negOnePow : K) • ⟨b.1 * a₃, by
              have hp : (p₁ + p₂ - 1) + p₃ = n - r := by omega
              exact hp ▸ SetLike.mul_mem_graded hb_deg ha₃_mem⟩ := by
          ext; exact hmul_comm
        rw [hsub_eq, map_smul]
        dsimp [ψ, LinearEquiv.ofEq]
        rw [hψ_Rm _ ⟨b.1, hb_deg, hdb0, rfl⟩, mul_zero])
    refine ⟨⟨0, η_full⟩, ?_⟩
    rw [MulMemClass.coe_mul]
    apply PoincareDualization.ext
    · dsimp [t_el]
      exact (map_zero dA).trans (zero_mul a₃).symm
    · exact hη_full
  · -- `t * inl([w]) = volumeClass hconn hA n`
    have hdw_P : poincareDualizationDiff hA n ⟨w, 0⟩ = 0 :=
      PoincareDualization.ext hdw_cyc (map_zero _)
    change t * (poincareDualizationInl hA n).cohomologyMap
        (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨w, hA.mem_cycles.mpr hdw_cyc⟩) =
      volumeClass hconn hA n
    rw [poincareDualizationInl_cohomologyMap_mk hA n hdw_cyc hdw_P]
    dsimp [t]
    rw [volumeClass_def, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul]
    apply PoincareDualization.ext
    · dsimp [t_el]
      rw [volumeElement_def]
      exact zero_mul w
    · change dualActLeft 0 0 +
          dualActRight (DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) r ψ) w =
        DirectSum.of (fun k ↦ 𝒜 (n - k) →ₗ[K] K) n (volumeFunctional hconn n)
      rw [dualActLeft_zero_left, zero_add,
        show w = (⟨w, hw_mem⟩ : 𝒜 m).1 from rfl, dualActRight_of_of]
      have hdeg : r + m = n := by omega
      ext k b
      by_cases hk : k = n
      · subst k
        rw [directSum_of_apply_of_eq n (r + m) n hdeg, DirectSum.of_eq_same]
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        have hb0 : b.1 ∈ 𝒜 0 := by
          convert b.2 using 2
          exact (sub_self n).symm
        obtain ⟨c, hc⟩ := hconn.2 b.1 hb0
        have hb_eq : b = c • ⟨1, by
            have h1 := SetLike.one_mem_graded 𝒜
            rwa [← sub_self n] at h1⟩ := by
          ext
          change b.1 = c • (1 : A)
          rw [← Algebra.algebraMap_eq_smul_one, hc]
        rw [hb_eq, map_smul, map_smul, map_smul, smul_eq_mul]
        congr 1
        rw [dualMulRight_apply]
        dsimp [ψ]
        have h_one_eq :
            (LinearEquiv.ofEq (𝒜 (n - r)) (𝒜 m) (congrArg 𝒜 hnr))
              ⟨w * 1, by
                have hp' : m + (n - (r + m)) = n - r := by omega
                rw [← hp']
                exact SetLike.mul_mem_graded hw_mem
                  ((LinearEquiv.ofEq (𝒜 (n - n)) (𝒜 (n - (r + m))) (congrArg 𝒜 (by omega)))
                    ⟨1, by have h1 := SetLike.one_mem_graded 𝒜; rwa [← sub_self n] at h1⟩).2⟩ =
              ⟨w, hw_mem⟩ := by
          ext; exact mul_one w
        have h_vol_one :
            volumeFunctional hconn n ⟨1, by
              have h1 := SetLike.one_mem_graded 𝒜; rwa [← sub_self n] at h1⟩ = 1 := by
          rw [volumeFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_coe]
          have h0 : (LinearEquiv.ofEq (𝒜 (n - n)) (𝒜 0) (congrArg 𝒜 (sub_self n)))
              ⟨1, by have h1 := SetLike.one_mem_graded 𝒜; rwa [← sub_self n] at h1⟩ =
              ⟨1, SetLike.one_mem_graded 𝒜⟩ := by
            ext; rfl
          rw [LinearEquiv.coe_coe, h0, connectedDegreeZeroEquiv_one]
        rw [h_one_eq, hψ_w, h_vol_one]
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hk]

end TaylorAndMSZ

end Papers.arxiv_2304_10296
