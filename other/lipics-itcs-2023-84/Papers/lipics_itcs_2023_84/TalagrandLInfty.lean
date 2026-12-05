module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.BoundedJunta
public import Papers.lipics_itcs_2023_84.Conjectures
public import Papers.lipics_itcs_2023_84.HammingExamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Talagrand's `L_∞` Conjecture Implies Aaronson–Ambainis (Claim 38)

This module proves **Claim 38** (`talagrandLInfty_implies_aaronsonAmbainis`,
`talagrandLInfty_implies_smallCoalition`) of "Fractional Certificates for Bounded Functions"
(`lipics-itcs-2023-84`), together with concrete intended-domain non-vacuity witnesses:

* Conjecture 37 (Talagrand's `L_∞` inequality) implies Conjecture 1 (Aaronson–Ambainis) and hence
  Conjecture 32 (small coalitions), proved via DFKO dimension reduction (`dfko_junta_approx`),
  band-partition pigeonhole, Theorem 13, Lemma 28, Claim 30, and total-influence potential reduction
  (`half_sum_totalInfluence_update`).
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Claim 38: Talagrand's `L_∞` Conjecture Implies Aaronson–Ambainis -/

private theorem expect_update_half {n : ℕ} (φ : BitString n → ℝ) (i : Fin n) :
    𝔼 y : BitString n, φ y =
      ((𝔼 y : BitString n, φ (Function.update y i false)) +
        (𝔼 y : BitString n, φ (Function.update y i true))) / 2 := by
  let e : BitString n ≃ BitString n :=
    { toFun := fun y => Function.update y i (!y i)
      invFun := fun y => Function.update y i (!y i)
      left_inv := fun y => by funext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun y => by funext k; by_cases hk : k = i <;> simp [hk] }
  have hswap : (𝔼 y : BitString n, φ (Function.update y i (!y i))) = 𝔼 y : BitString n, φ y :=
    Fintype.expect_equiv e (fun y => φ (e y)) φ (fun _ => rfl)
  have hpt : ∀ y : BitString n,
      φ (Function.update y i false) + φ (Function.update y i true) =
        φ y + φ (Function.update y i (!y i)) := by
    intro y
    cases hy : y i
    · have h0 : Function.update y i false = y := by
        funext k; by_cases hk : k = i <;> simp [hk, hy]
      simp [h0]
    · have h1 : Function.update y i true = y := by
        funext k; by_cases hk : k = i <;> simp [hk, hy]
      simp [h1, add_comm]
  rw [← Finset.expect_add_distrib]
  simp_rw [hpt, Finset.expect_add_distrib, hswap]
  ring

private theorem influence_restrictFn_eq_zero_of_mem {n : ℕ} (f : BitString n → ℝ)
    (P : Finset (Fin n)) (a : BitString n) {i : Fin n} (hi : i ∈ P) :
    influence i (restrictFn f P a) = 0 := by
  have hd : ∀ y : BitString n, derivative i (restrictFn f P a) y = 0 := by
    intro y
    unfold derivative
    rw [restrictFn_apply, restrictFn_apply]
    have heq : projSubcube P a (Function.update y i false) =
        projSubcube P a (Function.update y i true) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [projSubcube_apply, hi]
      · by_cases hkP : k ∈ P <;> simp [projSubcube_apply, hkP, hk]
    rw [heq, sub_self, zero_div]
  simp [influence, hd]

private theorem junta_compress {n d : ℕ} {g : BitString n → ℝ} (J : Finset (Fin n))
    (hdep : DependsOn g (J : Set (Fin n))) (hg_bd : IsBoundedCube g)
    (hg_deg : HasDegreeLe g d) :
    ∃ g' : BitString (#J) → ℝ,
      IsBoundedCube g' ∧ HasDegreeLe g' d ∧ cubeVar g' = cubeVar g ∧
      ∀ k : Fin (#J), ∃ i ∈ J, influence k g' = influence i g := by
  classical
  let e : J ≃ Fin (#J) := J.equivFin
  let lift : BitString (#J) → BitString n :=
    fun u i => if h : i ∈ J then u (e ⟨i, h⟩) else false
  let proj : BitString n → BitString (#J) :=
    fun x k => x (e.symm k).1
  let g' : BitString (#J) → ℝ := fun u => g (lift u)
  have hlift_proj : ∀ x : BitString n, g' (proj x) = g x := by
    intro x
    refine hdep fun i hi => ?_
    have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp [lift, proj, hi']
  have hexp_proj : ∀ φ : BitString (#J) → ℝ,
      (𝔼 x : BitString n, φ (proj x)) = 𝔼 u : BitString (#J), φ u := by
    intro φ
    have hsum : ∑ x : BitString n, φ (proj x) =
        (2 : ℝ) ^ (n - #J) * ∑ u : BitString (#J), φ u := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (BitString n)),
          proj x ∈ (Finset.univ : Finset (BitString (#J))) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => φ (proj x)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : (Finset.univ : Finset (BitString n)).filter (fun x => proj x = u) =
          subcube J (lift u) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subcube]
        constructor
        · intro hx i hi
          have := congrFun hx (e ⟨i, hi⟩)
          simpa [proj, lift, hi] using this
        · intro hx
          funext k
          have hkJ : (e.symm k).1 ∈ J := (e.symm k).2
          have := hx (e.symm k).1 hkJ
          simpa [proj, lift, hkJ] using this
      have hconst : ∑ x ∈ (Finset.univ : Finset (BitString n)).filter (fun x => proj x = u),
          φ (proj x) = ∑ _x ∈ subcube J (lift u), φ u := by
        rw [hfib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hpx : proj x = u := by
          funext k
          have hkJ : (e.symm k).1 ∈ J := (e.symm k).2
          have := (Finset.mem_filter.mp hx).2 (e.symm k).1 hkJ
          simpa [proj, lift, hkJ] using this
        rw [hpx]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_subcube]
      push_cast
      ring
    have hcard_n : (#(Finset.univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hcard_m : (#(Finset.univ : Finset (BitString (#J))) : ℝ) = (2 : ℝ) ^ (#J) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hle : #J ≤ n := by simpa using Finset.card_le_univ J
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - #J) * (2 : ℝ) ^ (#J) := by
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, hcard_n, hcard_m, hpow]
    field_simp
  have hg'_bd : IsBoundedCube g' := fun u => hg_bd (lift u)
  have hg'_deg : HasDegreeLe g' d := by
    let L : (BitString n → ℝ) →ₗ[ℝ] (BitString (#J) → ℝ) :=
      { toFun := fun φ u => φ (lift u)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change L g ∈ lowDegree ℝ (Fin (#J)) d
    have hle : lowDegree ℝ (Fin n) d ≤ (lowDegree ℝ (Fin (#J)) d).comap L := by
      rw [lowDegree, Submodule.span_le]
      rintro _ ⟨S, hS, rfl⟩
      change (fun u : BitString (#J) => monomial ℝ S (lift u)) ∈ lowDegree ℝ (Fin (#J)) d
      by_cases hSJ : S ⊆ J
      · let T : Finset (Fin (#J)) := S.attach.image fun i => e ⟨i.1, hSJ i.2⟩
        have hT_card : #T ≤ d := by
          refine (Finset.card_image_le.trans ?_).trans hS
          rw [Finset.card_attach]
        have hmon : (fun u : BitString (#J) => monomial ℝ S (lift u)) = monomial ℝ T := by
          funext u
          simp only [monomial, T]
          have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach,
              e ⟨a.1, hSJ a.2⟩ = e ⟨b.1, hSJ b.2⟩ → a = b := by
            intro a _ b _ hab
            exact Subtype.ext (Subtype.mk.inj (e.injective hab))
          rw [Finset.prod_image hinj, ← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun ⟨i, hiS⟩ _ => ?_
          simp [lift, hSJ hiS]
        rw [hmon]
        exact monomial_mem_lowDegree hT_card
      · obtain ⟨i₀, hi₀S, hi₀J⟩ := Finset.not_subset.mp hSJ
        have hzero : (fun u : BitString (#J) => monomial ℝ S (lift u)) = 0 := by
          funext u
          simp only [Pi.zero_apply, monomial]
          refine Finset.prod_eq_zero hi₀S ?_
          simp [lift, hi₀J, bitVal]
        rw [hzero]
        exact Submodule.zero_mem _
    exact hle hg_deg
  have hvar_eq : cubeVar g' = cubeVar g := by
    have hmean : (𝔼 u : BitString (#J), g' u) = 𝔼 x : BitString n, g x := by
      rw [← hexp_proj g']
      exact Finset.expect_congr rfl fun x _ => hlift_proj x
    rw [cubeVar_eq, cubeVar_eq]
    rw [hmean, ← hexp_proj (fun u => (g' u - 𝔼 y : BitString n, g y) ^ 2)]
    exact Finset.expect_congr rfl fun x _ => by rw [hlift_proj x]
  refine ⟨g', hg'_bd, hg'_deg, hvar_eq, fun k => ⟨(e.symm k).1, (e.symm k).2, ?_⟩⟩
  let i := (e.symm k).1
  have hiJ : i ∈ J := (e.symm k).2
  have hderiv : ∀ x : BitString n, derivative k g' (proj x) = derivative i g x := by
    intro x
    unfold derivative
    have hsub : ∀ b : Bool, g' (Function.update (proj x) k b) = g (Function.update x i b) := by
      intro b
      refine hdep fun j hj => ?_
      have hj' : j ∈ J := Finset.mem_coe.mp hj
      by_cases hji : j = i
      · subst hji
        have hek : e ⟨i, hj'⟩ = k := e.apply_symm_apply k
        simp [lift, hj', hek]
      · have hene : e ⟨j, hj'⟩ ≠ k := by
          intro heq
          apply hji
          have hsub_eq : (⟨j, hj'⟩ : J) = e.symm k := (Equiv.eq_symm_apply e).mpr heq
          exact Subtype.mk.inj hsub_eq
        simp [lift, proj, hj', hene, hji]
    rw [hsub false, hsub true]
  unfold influence
  rw [← hexp_proj (fun u => derivative k g' u ^ 2)]
  exact Finset.expect_congr rfl fun x _ => by rw [hderiv x]

private theorem pow_add_exp_le {D : ℝ} (hD : 1 ≤ D) {a b : ℕ} :
    D ^ a ≤ D ^ (a + b) :=
  pow_le_pow_right₀ hD (Nat.le_add_right a b)

private theorem logb_two_le_two_mul {X : ℝ} (hX : 0 < X) :
    Real.logb 2 X ≤ 2 * X := by
  have h14 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hsq : (9 / 16 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h2 : (3 / 4 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h14 2
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    exact h2
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at hsq
    have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact hexp_lt
  have hlog1 : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos hX
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

private theorem card_flip_mem_eq {m : ℕ} (B : Finset (BitString m)) (k : Fin m) :
    #(Finset.univ.filter fun u : BitString m => Function.update u k (!u k) ∈ B) = #B := by
  classical
  refine Finset.card_bij (fun u _ => Function.update u k (!u k)) ?_ ?_ ?_
  · intro u hu; exact (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ heq
    funext j
    by_cases hj : j = k
    · subst hj
      have := congrFun heq j
      simp only [Function.update_self] at this
      cases hu1 : u₁ j <;> cases hu2 : u₂ j <;> simp_all
    · have := congrFun heq j
      simpa [hj] using this
  · intro v hv
    refine ⟨Function.update v k (!v k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hid : Function.update (Function.update v k (!v k)) k
          (!(Function.update v k (!v k) k)) = v := by
        funext j; by_cases hj : j = k <;> simp [hj]
      rw [hid]
      exact hv
    · funext j; by_cases hj : j = k <;> simp [hj]

private theorem band_partition_contradiction {C₀ : ℝ} {K₀ : ℕ}
    (hTal : ∀ {m : ℕ}, 0 < m → ∀ (X Y : Finset (BitString m)), X.Nonempty → Y.Nonempty →
      ∀ {τ : ℝ}, 0 < τ → (∀ i : Fin m, infSet X i ≤ τ) → (∀ i : Fin m, infSet Y i ≤ τ) →
        ∃ x ∈ X, lInftyDistConv x Y ≤ C₀ * τ ^ (1 / (K₀ : ℝ)))
    {m : ℕ} (hm_pos : 0 < m) {g' : BitString m → ℝ} (hg'_bd : IsBoundedCube g')
    {ε' Q τ : ℝ} {M : ℕ} (hε'_pos : 0 < ε') (hQpos : 0 < Q) (hτ_pos : 0 < τ)
    (hM_pos : 0 < (M : ℝ)) (hM_pos_nat : 0 < M) (hM_ge : 4 / (ε' * τ) ≤ (M : ℝ))
    (hvar_9 : 9 * ε' ≤ cubeVar g') (hfc_le : fcEps g' ε' ≤ Q)
    (hTal_bd : C₀ * τ ^ (1 / (K₀ : ℝ)) ≤ 1 / (2 * Q))
    (hinf_small : ∀ k : Fin m, influence k g' ≤ ε' * (ε' / (M : ℝ)) ^ 2 * τ / 4) : False := by
  classical
  set β : ℝ := ε' / (M : ℝ)
  have hβ_pos : 0 < β := div_pos hε'_pos hM_pos
  set μ : ℝ := 𝔼 u : BitString m, g' u
  let bandY : Fin M → Finset (BitString m) := fun j =>
    Finset.univ.filter fun u =>
      μ + ε' + (j : ℝ) * β ≤ g' u ∧ g' u < μ + ε' + ((j : ℝ) + 1) * β
  let bandX : Fin M → Finset (BitString m) := fun j =>
    Finset.univ.filter fun u =>
      μ - ε' - ((j : ℝ) + 1) * β < g' u ∧ g' u ≤ μ - ε' - (j : ℝ) * β
  have hcard_univ : (#(Finset.univ : Finset (BitString m)) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hdisjY : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (bandY j₁) (bandY j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hu1 := (Finset.mem_filter.mp h1).2
    have hu2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hstep : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hstep : ((j₂ : ℕ) : ℝ) + 1 ≤ ((j₁ : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hexistsY : ∃ jY : Fin M, (#(bandY jY) : ℝ) ≤ (2 : ℝ) ^ m / (M : ℝ) := by
    have hsumY_le : ∑ j : Fin M, (#(bandY j) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hsub : Finset.univ.biUnion bandY ⊆ (Finset.univ : Finset (BitString m)) :=
        Finset.subset_univ _
      have hdisj' : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint bandY :=
        fun j₁ _ j₂ _ hne => hdisjY j₁ j₂ hne
      calc
        ∑ j : Fin M, (#(bandY j) : ℝ)
            = (#(Finset.univ.biUnion bandY) : ℝ) := by
              exact_mod_cast (Finset.card_biUnion hdisj').symm
        _ ≤ (#(Finset.univ : Finset (BitString m)) : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (2 : ℝ) ^ m := hcard_univ
    by_contra hall
    push Not at hall
    have hgt : ∑ j : Fin M, (2 : ℝ) ^ m / (M : ℝ) < ∑ j : Fin M, (#(bandY j) : ℝ) :=
      Finset.sum_lt_sum (fun j _ => (hall j).le)
        ⟨⟨0, hM_pos_nat⟩, Finset.mem_univ _, hall ⟨0, hM_pos_nat⟩⟩
    have hsum_eq : ∑ _j : Fin M, (2 : ℝ) ^ m / (M : ℝ) = (2 : ℝ) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  obtain ⟨jY, hjY⟩ := hexistsY
  have hdisjX : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (bandX j₁) (bandX j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hu1 := (Finset.mem_filter.mp h1).2
    have hu2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hstep : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hstep : ((j₂ : ℕ) : ℝ) + 1 ≤ ((j₁ : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hexistsX : ∃ jX : Fin M, (#(bandX jX) : ℝ) ≤ (2 : ℝ) ^ m / (M : ℝ) := by
    have hsumX_le : ∑ j : Fin M, (#(bandX j) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hsub : Finset.univ.biUnion bandX ⊆ (Finset.univ : Finset (BitString m)) :=
        Finset.subset_univ _
      have hdisj' : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint bandX :=
        fun j₁ _ j₂ _ hne => hdisjX j₁ j₂ hne
      calc
        ∑ j : Fin M, (#(bandX j) : ℝ)
            = (#(Finset.univ.biUnion bandX) : ℝ) := by
              exact_mod_cast (Finset.card_biUnion hdisj').symm
        _ ≤ (#(Finset.univ : Finset (BitString m)) : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (2 : ℝ) ^ m := hcard_univ
    by_contra hall
    push Not at hall
    have hgt : ∑ j : Fin M, (2 : ℝ) ^ m / (M : ℝ) < ∑ j : Fin M, (#(bandX j) : ℝ) :=
      Finset.sum_lt_sum (fun j _ => (hall j).le)
        ⟨⟨0, hM_pos_nat⟩, Finset.mem_univ _, hall ⟨0, hM_pos_nat⟩⟩
    have hsum_eq : ∑ _j : Fin M, (2 : ℝ) ^ m / (M : ℝ) = (2 : ℝ) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  obtain ⟨jX, hjX⟩ := hexistsX
  let Y : Finset (BitString m) :=
    Finset.univ.filter fun u => μ + ε' + ((jY : ℝ) + 1) * β ≤ g' u
  let X : Finset (BitString m) :=
    Finset.univ.filter fun u => g' u ≤ μ - ε' - ((jX : ℝ) + 1) * β
  have hY_card : 2 * ε' * (2 : ℝ) ^ m ≤ (#Y : ℝ) := by
    have hsub : Finset.univ.filter (fun u => μ + 2 * ε' ≤ g' u) ⊆ Y := by
      intro u hu
      have hu' : μ + 2 * ε' ≤ g' u := (Finset.mem_filter.mp hu).2
      have hj_le : ((jY : ℝ) + 1) * β ≤ ε' := by
        have h1 : (jY : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast jY.isLt
        calc
          ((jY : ℝ) + 1) * β ≤ (M : ℝ) * (ε' / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hβ_pos.le
          _ = ε' := mul_div_cancel₀ _ hM_pos.ne'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have htail := (tail_card_ge_of_le_cubeVar hg'_bd hε'_pos
      (by positivity : 0 ≤ 2 * ε') le_rfl hvar_9).1
    exact htail.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hX_card : 2 * ε' * (2 : ℝ) ^ m ≤ (#X : ℝ) := by
    have hsub : Finset.univ.filter (fun u => g' u ≤ μ - 2 * ε') ⊆ X := by
      intro u hu
      have hu' : g' u ≤ μ - 2 * ε' := (Finset.mem_filter.mp hu).2
      have hj_le : ((jX : ℝ) + 1) * β ≤ ε' := by
        have h1 : (jX : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast jX.isLt
        calc
          ((jX : ℝ) + 1) * β ≤ (M : ℝ) * (ε' / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hβ_pos.le
          _ = ε' := mul_div_cancel₀ _ hM_pos.ne'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have htail := (tail_card_ge_of_le_cubeVar hg'_bd hε'_pos
      (by positivity : 0 ≤ 2 * ε') le_rfl hvar_9).2
    exact htail.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hXne : X.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le (by positivity) hX_card
    exact_mod_cast h)
  have hYne : Y.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#Y : ℝ) := lt_of_lt_of_le (by positivity) hY_card
    exact_mod_cast h)
  have hinf_diff_bound : ∀ k : Fin m,
      (#(Finset.univ.filter fun u : BitString m =>
          β ≤ |g' u - g' (Function.update u k (!u k))|) : ℝ) ≤
        4 / β ^ 2 * (2 : ℝ) ^ m * influence k g' := by
    intro k
    let S : Finset (BitString m) := Finset.univ.filter fun u =>
      β ≤ |g' u - g' (Function.update u k (!u k))|
    have hpt : ∀ u ∈ S, β ^ 2 / 4 ≤ derivative k g' u ^ 2 := by
      intro u hu
      have hu' : β ≤ |g' u - g' (Function.update u k (!u k))| := (Finset.mem_filter.mp hu).2
      have hderiv_eq : |derivative k g' u| = |g' u - g' (Function.update u k (!u k))| / 2 := by
        unfold derivative
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        cases hok : u k
        · have h0 : Function.update u k false = u := by
            funext j; by_cases hj : j = k <;> simp [hj, hok]
          simp [h0]
        · have h1 : Function.update u k true = u := by
            funext j; by_cases hj : j = k <;> simp [hj, hok]
          simp [h1, abs_sub_comm]
      have hsq : (β / 2) ^ 2 ≤ (derivative k g' u) ^ 2 := by
        rw [← sq_abs (derivative k g' u)]
        nlinarith [hderiv_eq]
      linarith
    have hsum : ∑ _u ∈ S, β ^ 2 / 4 ≤ ∑ u : BitString m, derivative k g' u ^ 2 :=
      (Finset.sum_le_sum hpt).trans (Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hinf_eq : ∑ u : BitString m, derivative k g' u ^ 2 = (2 : ℝ) ^ m * influence k g' := by
      unfold influence
      rw [Finset.expect_eq_sum_div_card, hcard_univ]
      field_simp
    rw [hinf_eq] at hsum
    rw [← le_div_iff₀ (by positivity)] at hsum
    refine hsum.trans_eq ?_
    ring
  have hdiv1 : ((2 : ℝ) ^ m / (M : ℝ)) / (2 * ε' * (2 : ℝ) ^ m) ≤ τ / 8 := by
    have : 1 / (M : ℝ) ≤ ε' * τ / 4 := by
      rw [div_le_iff₀ hM_pos]
      calc
        (1 : ℝ) = (ε' * τ / 4) * (4 / (ε' * τ)) := by field_simp
        _ ≤ (ε' * τ / 4) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge (by positivity)
    calc
      ((2 : ℝ) ^ m / (M : ℝ)) / (2 * ε' * (2 : ℝ) ^ m)
          = (1 / (M : ℝ)) / (2 * ε') := by field_simp
      _ ≤ (ε' * τ / 4) / (2 * ε') := div_le_div_of_nonneg_right this (by positivity)
      _ = τ / 8 := by field_simp; ring
  have hdiv2 : ∀ k : Fin m,
      (4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') / (2 * ε' * (2 : ℝ) ^ m) ≤ τ / 2 := by
    intro k
    have hinfk : influence k g' ≤ ε' * β ^ 2 * τ / 4 := hinf_small k
    calc
      (4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') / (2 * ε' * (2 : ℝ) ^ m)
          = 2 * influence k g' / (ε' * β ^ 2) := by field_simp; ring
      _ ≤ 2 * (ε' * β ^ 2 * τ / 4) / (ε' * β ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = τ / 2 := by field_simp; ring
  have hinfY_tau : ∀ k : Fin m, infSet Y k ≤ τ := by
    intro k
    rw [infSet_eq_of_nonempty hYne]
    let F1 : Finset (BitString m) := Finset.univ.filter fun u =>
      Function.update u k (!u k) ∈ bandY jY
    let F2 : Finset (BitString m) := Finset.univ.filter fun u =>
      β ≤ |g' u - g' (Function.update u k (!u k))|
    have hsub : Y.filter (fun u => Function.update u k (!u k) ∉ Y) ⊆ F1 ∪ F2 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huY, hnotY⟩
      have hu_ge : μ + ε' + ((jY : ℝ) + 1) * β ≤ g' u := (Finset.mem_filter.mp huY).2
      have hf_lt : g' (Function.update u k (!u k)) < μ + ε' + ((jY : ℝ) + 1) * β := by
        by_contra hge
        push Not at hge
        exact hnotY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      by_cases hlow : μ + ε' + (jY : ℝ) * β ≤ g' (Function.update u k (!u k))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, hf_lt⟩⟩)
      · push Not at hlow
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hdiff : ((jY : ℝ) + 1) * β - (jY : ℝ) * β ≤
            |g' u - g' (Function.update u k (!u k))| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        linarith
    have hF1_card : (#F1 : ℝ) ≤ (2 : ℝ) ^ m / (M : ℝ) := by
      rw [card_flip_mem_eq (bandY jY) k]
      exact hjY
    have hnum_le : (#(Y.filter fun u => Function.update u k (!u k) ∉ Y) : ℝ) ≤
        (2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g' := by
      have h1 : (#(Y.filter fun u => Function.update u k (!u k) ∉ Y) : ℝ) ≤
          (#F1 : ℝ) + (#F2 : ℝ) := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le F1 F2)
        exact_mod_cast this
      exact h1.trans (add_le_add hF1_card (hinf_diff_bound k))
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g' :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (influence_nonneg k g'))
    calc
      (#(Y.filter fun u => Function.update u k (!u k) ∉ Y) : ℝ) / (#Y : ℝ)
          ≤ ((2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') /
              (2 * ε' * (2 : ℝ) ^ m) :=
            div_le_div₀ hrhs_nn hnum_le (by positivity) hY_card
      _ = ((2 : ℝ) ^ m / (M : ℝ)) / (2 * ε' * (2 : ℝ) ^ m) +
            (4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') / (2 * ε' * (2 : ℝ) ^ m) :=
          add_div _ _ _
      _ ≤ τ / 8 + τ / 2 := add_le_add hdiv1 (hdiv2 k)
      _ ≤ τ := by linarith
  have hinfX_tau : ∀ k : Fin m, infSet X k ≤ τ := by
    intro k
    rw [infSet_eq_of_nonempty hXne]
    let F1 : Finset (BitString m) := Finset.univ.filter fun u =>
      Function.update u k (!u k) ∈ bandX jX
    let F2 : Finset (BitString m) := Finset.univ.filter fun u =>
      β ≤ |g' u - g' (Function.update u k (!u k))|
    have hsub : X.filter (fun u => Function.update u k (!u k) ∉ X) ⊆ F1 ∪ F2 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huX, hnotX⟩
      have hu_le : g' u ≤ μ - ε' - ((jX : ℝ) + 1) * β := (Finset.mem_filter.mp huX).2
      have hf_gt : μ - ε' - ((jX : ℝ) + 1) * β < g' (Function.update u k (!u k)) := by
        by_contra hle
        push Not at hle
        exact hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      by_cases hhi : g' (Function.update u k (!u k)) ≤ μ - ε' - (jX : ℝ) * β
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_gt, hhi⟩⟩)
      · push Not at hhi
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hdiff : ((jX : ℝ) + 1) * β - (jX : ℝ) * β ≤
            |g' u - g' (Function.update u k (!u k))| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        linarith
    have hF1_card : (#F1 : ℝ) ≤ (2 : ℝ) ^ m / (M : ℝ) := by
      rw [card_flip_mem_eq (bandX jX) k]
      exact hjX
    have hnum_le : (#(X.filter fun u => Function.update u k (!u k) ∉ X) : ℝ) ≤
        (2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g' := by
      have h1 : (#(X.filter fun u => Function.update u k (!u k) ∉ X) : ℝ) ≤
          (#F1 : ℝ) + (#F2 : ℝ) := by
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le F1 F2)
        exact_mod_cast this
      exact h1.trans (add_le_add hF1_card (hinf_diff_bound k))
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g' :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (influence_nonneg k g'))
    calc
      (#(X.filter fun u => Function.update u k (!u k) ∉ X) : ℝ) / (#X : ℝ)
          ≤ ((2 : ℝ) ^ m / (M : ℝ) + 4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') /
              (2 * ε' * (2 : ℝ) ^ m) :=
            div_le_div₀ hrhs_nn hnum_le (by positivity) hX_card
      _ = ((2 : ℝ) ^ m / (M : ℝ)) / (2 * ε' * (2 : ℝ) ^ m) +
            (4 / β ^ 2 * (2 : ℝ) ^ m * influence k g') / (2 * ε' * (2 : ℝ) ^ m) :=
          add_div _ _ _
      _ ≤ τ / 8 + τ / 2 := add_le_add hdiv1 (hdiv2 k)
      _ ≤ τ := by linarith
  obtain ⟨x, hxX, hx_dist⟩ := hTal hm_pos X Y hXne hYne hτ_pos hinfX_tau hinfY_tau
  have hdiff : ∀ y ∈ Y, ε' ≤ |g' x - g' y| := by
    intro y hy
    have hx' : g' x ≤ μ - ε' - ((jX : ℝ) + 1) * β := (Finset.mem_filter.mp hxX).2
    have hy' : μ + ε' + ((jY : ℝ) + 1) * β ≤ g' y := (Finset.mem_filter.mp hy).2
    have hjX0 : (0 : ℝ) ≤ ((jX : ℝ) + 1) * β := by positivity
    have hjY0 : (0 : ℝ) ≤ ((jY : ℝ) + 1) * β := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have h28 := inv_fcEpsAt_le_lInftyDistConv g' hε'_pos x hYne hdiff
  have hfc_pos : 0 < fcEpsAt g' ε' x := by
    rcases hYne with ⟨y₀, hy₀⟩
    let B₀ : Block m := Finset.univ.filter fun k => x k ≠ y₀ k
    have hflip : flipBlock B₀ x = y₀ := by
      funext k
      by_cases h : x k = y₀ k
      · have hnot : k ∉ B₀ := by simp [B₀, h]
        rw [flipBlock_apply_of_notMem hnot, h]
      · have hmem : k ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [flipBlock_apply_of_mem hmem]
        cases hx' : x k <;> cases hy' : y₀ k <;> simp_all
    have hS : (sensBlocksEps g' ε' x).Nonempty := ⟨B₀, by
      rw [mem_sensBlocksEps, hflip, abs_sub_comm]
      exact hdiff y₀ hy₀⟩
    obtain ⟨v, _, _, _, _, _, _, _, hsmooth, hpC⟩ := exists_optimal_smooth_cover hm_pos hS
    have hvpos : 0 < v := by
      have h := inv_card_le_pSmooth hm_pos hS (empty_notMem_sensBlocksEps hε'_pos x)
      rw [hsmooth] at h
      exact lt_of_lt_of_le (by positivity) h
    rw [fcEpsAt_eq_of_nonempty hS, hpC]
    exact inv_pos.mpr hvpos
  have hfc_le_Q : fcEpsAt g' ε' x ≤ Q := (fcEpsAt_le_fcEps g' ε' x).trans hfc_le
  have hinv_ge : Q⁻¹ ≤ (fcEpsAt g' ε' x)⁻¹ := inv_anti₀ hfc_pos hfc_le_Q
  have hcontra := (hinv_ge.trans h28).trans (hx_dist.trans hTal_bd)
  have : Q⁻¹ ≤ (2 * Q)⁻¹ := by simpa [one_div] using hcontra
  have : 2 * Q ≤ Q := (inv_le_inv₀ hQpos (by positivity)).mp this
  linarith

private theorem talagrand_hm2_params {C₀ C₀' Q_c τ_c C_ι : ℝ} {K₀ d m : ℕ}
    {D ε δ d₁ τ_dfko ι_goal : ℝ}
    (hC₀_le : C₀ ≤ C₀') (hC₀'_ge1 : 1 ≤ C₀')
    (hQ_c : Q_c = 84934656 * 16777220 ^ 16 * 144 ^ 4 + 1)
    (hτ_c : τ_c = (2 * C₀' * Q_c) ^ K₀)
    (hC_ι : C_ι = 4 * 144 ^ 3 * (576 * τ_c + 2) ^ 2 * τ_c)
    (hK₀ : 1 ≤ K₀) (hε : 0 < ε) (hD1 : 1 ≤ D)
    (hd₁ : d₁ = max (d : ℝ) 1) (hd₁_le_D : d₁ ≤ D) (heinv_le_D : 1 / ε ≤ D)
    (hδ : δ = ε ^ 2 / 32)
    (hτ_dfko : τ_dfko = δ ^ 3 / (256 * d₁ ^ 8 * (9 : ℝ) ^ d))
    (hι_goal : ι_goal = 1 / (C_ι * D ^ (10 + 768 * K₀)))
    (hm_pos : 0 < m) (hJ_card : (m : ℝ) ≤ (d : ℝ) / τ_dfko) :
    let ε' : ℝ := ε ^ 2 / 144
    let Q : ℝ := Q_c * D ^ 256
    let τ : ℝ := 1 / (τ_c * D ^ (256 * K₀))
    let M : ℕ := Nat.ceil (4 / (ε' * τ)) + 1
    let β : ℝ := ε' / (M : ℝ)
    0 < ε' ∧ 0 < Q ∧ 0 < τ ∧ (0 : ℝ) < M ∧ 0 < M ∧
      4 / (ε' * τ) ≤ (M : ℝ) ∧
      C₀ * τ ^ (1 / (K₀ : ℝ)) ≤ 1 / (2 * Q) ∧
      ι_goal ≤ ε' * β ^ 2 * τ / 4 ∧
      84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16 / ε' ^ 4 ≤ Q := by
  dsimp only
  have hD_pos : 0 < D := by linarith
  have hd₁_pos : 0 < d₁ := hd₁ ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hτ_dfko_pos : 0 < τ_dfko := by rw [hτ_dfko, hδ]; positivity
  have hQc_ge1 : 1 ≤ Q_c := by rw [hQ_c]; norm_num
  have hτc_ge1 : 1 ≤ τ_c := by
    rw [hτ_c]
    exact one_le_pow₀ (by nlinarith)
  have hQc_pos : 0 < Q_c := by linarith
  have hτc_pos : 0 < τ_c := by linarith
  have hJ_ub : (m : ℝ) ≤ 8388608 * D ^ 15 * (2 : ℝ) ^ (4 * d) := by
    have hdiv : (d : ℝ) / τ_dfko ≤ 8388608 * d₁ ^ 9 * (9 : ℝ) ^ d / ε ^ 6 := by
      have hd_le : (d : ℝ) ≤ d₁ := hd₁ ▸ le_max_left _ _
      calc
        (d : ℝ) / τ_dfko ≤ d₁ / τ_dfko := div_le_div_of_nonneg_right hd_le (by positivity)
        _ = 8388608 * d₁ ^ 9 * (9 : ℝ) ^ d / ε ^ 6 := by
            rw [hτ_dfko, hδ]; field_simp; ring
    have h9_le : (9 : ℝ) ^ d ≤ (2 : ℝ) ^ (4 * d) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have hd9 : d₁ ^ 9 ≤ D ^ 9 := pow_le_pow_left₀ hd₁_pos.le hd₁_le_D 9
    have he6 : (1 / ε) ^ 6 ≤ D ^ 6 := pow_le_pow_left₀ (by positivity) heinv_le_D 6
    have h1 : 8388608 * d₁ ^ 9 / ε ^ 6 ≤ 8388608 * D ^ 15 := by
      have hmul : d₁ ^ 9 * (1 / ε) ^ 6 ≤ D ^ 9 * D ^ 6 :=
        mul_le_mul hd9 he6 (by positivity) (by positivity)
      calc
        8388608 * d₁ ^ 9 / ε ^ 6 = 8388608 * (d₁ ^ 9 * (1 / ε) ^ 6) := by ring
        _ ≤ 8388608 * (D ^ 9 * D ^ 6) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 8388608 * D ^ 15 := by ring
    calc
      (m : ℝ) ≤ (d : ℝ) / τ_dfko := hJ_card
      _ ≤ 8388608 * d₁ ^ 9 * (9 : ℝ) ^ d / ε ^ 6 := hdiv
      _ = (8388608 * d₁ ^ 9 / ε ^ 6) * (9 : ℝ) ^ d := by ring
      _ ≤ (8388608 * D ^ 15) * (2 : ℝ) ^ (4 * d) :=
          mul_le_mul h1 h9_le (by positivity) (by positivity)
  have hlog_ub : Real.logb 2 (m : ℝ) ≤ 16777220 * D ^ 15 := by
    have hlogm_le : Real.logb 2 (m : ℝ) ≤
        Real.logb 2 (8388608 * D ^ 15 * (2 : ℝ) ^ (4 * d)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hJ_ub
    have hsplit : Real.logb 2 (8388608 * D ^ 15 * (2 : ℝ) ^ (4 * d)) =
        Real.logb 2 (8388608 * D ^ 15) + 4 * (d : ℝ) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      rw [h22]
      push_cast
      ring
    have hlog_lin : Real.logb 2 (8388608 * D ^ 15) ≤ 2 * (8388608 * D ^ 15) :=
      logb_two_le_two_mul (by positivity)
    have hd_le_pow : 4 * (d : ℝ) ≤ 4 * D ^ 15 := by
      have hd_le_D' : (d : ℝ) ≤ D := (hd₁ ▸ le_max_left _ _).trans hd₁_le_D
      have hDpow : D ≤ D ^ 15 := by simpa using pow_add_exp_le hD1 (a := 1) (b := 14)
      linarith
    linarith
  set ε' : ℝ := ε ^ 2 / 144
  have hε'_pos : 0 < ε' := by positivity
  have hε'_ge : 1 / (144 * D ^ 2) ≤ ε' := by
    have he2 : (1 / ε) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) heinv_le_D 2
    have h144 : 144 * (1 / ε) ^ 2 ≤ 144 * D ^ 2 := mul_le_mul_of_nonneg_left he2 (by norm_num)
    have hle1 : 1 / (144 * D ^ 2) ≤ 1 / (144 * (1 / ε) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) h144
    refine hle1.trans_eq ?_
    dsimp only [ε']
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Q_c * D ^ 256 := ⟨_, rfl⟩
  have hQ_pos : 0 < Q := by rw [hQ]; positivity
  have hfc_bd : 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16 / ε' ^ 4 ≤ Q := by
    have hd_pow8 : (max (d : ℝ) 1) ^ 8 ≤ D ^ 8 := by
      rw [← hd₁]
      exact pow_le_pow_left₀ hd₁_pos.le hd₁_le_D 8
    have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog16 : (Real.logb 2 (m : ℝ)) ^ 16 ≤ (16777220 * D ^ 15) ^ 16 :=
      pow_le_pow_left₀ hlog_nn hlog_ub 16
    have hε'4 : (1 / ε') ^ 4 ≤ (144 * D ^ 2) ^ 4 := by
      have hinv : 1 / ε' ≤ 144 * D ^ 2 := by
        rw [div_le_iff₀ hε'_pos]
        have hmul := mul_le_mul_of_nonneg_right hε'_ge (by positivity : 0 ≤ 144 * D ^ 2)
        rw [div_mul_cancel₀ _ (by positivity), mul_comm] at hmul
        exact hmul
      exact pow_le_pow_left₀ (by positivity) hinv 4
    have hprod1 : (max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16 ≤
        D ^ 8 * (16777220 * D ^ 15) ^ 16 :=
      mul_le_mul hd_pow8 hlog16 (by positivity) (by positivity)
    have hprod2 : 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16 / ε' ^ 4 ≤
        84934656 * (D ^ 8 * (16777220 * D ^ 15) ^ 16) * (144 * D ^ 2) ^ 4 := by
      have h849 : 84934656 * ((max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16) ≤
          84934656 * (D ^ 8 * (16777220 * D ^ 15) ^ 16) :=
        mul_le_mul_of_nonneg_left hprod1 (by norm_num)
      calc
        84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16 / ε' ^ 4
            = 84934656 * ((max (d : ℝ) 1) ^ 8 * (Real.logb 2 (m : ℝ)) ^ 16) *
                (1 / ε') ^ 4 := by ring
        _ ≤ 84934656 * (D ^ 8 * (16777220 * D ^ 15) ^ 16) * (144 * D ^ 2) ^ 4 :=
            mul_le_mul h849 hε'4 (by positivity) (by positivity)
    have hpoly : 84934656 * (D ^ 8 * (16777220 * D ^ 15) ^ 16) * (144 * D ^ 2) ^ 4 ≤ Q := by
      have hD256 : 0 ≤ D ^ 256 := by positivity
      have hcoef : (84934656 * 16777220 ^ 16 * 144 ^ 4 : ℝ) ≤ Q_c := by
        rw [hQ_c]; norm_num
      have heq : 84934656 * (D ^ 8 * (16777220 * D ^ 15) ^ 16) * (144 * D ^ 2) ^ 4 =
          (84934656 * 16777220 ^ 16 * 144 ^ 4) * D ^ 256 := by ring
      rw [heq, hQ]
      exact mul_le_mul_of_nonneg_right hcoef hD256
    exact hprod2.trans hpoly
  set τ : ℝ := 1 / (τ_c * D ^ (256 * K₀))
  have hτ_pos : 0 < τ := by positivity
  have hτ_eq : τ = (1 / (2 * C₀' * Q)) ^ K₀ := by
    dsimp only [τ]
    rw [hτ_c, hQ, one_div_pow, one_div, one_div, inv_inj]
    calc
      (2 * C₀' * Q_c) ^ K₀ * D ^ (256 * K₀) = (2 * C₀' * Q_c) ^ K₀ * (D ^ 256) ^ K₀ := by
        rw [← pow_mul]
      _ = (2 * C₀' * (Q_c * D ^ 256)) ^ K₀ := by
        rw [← mul_pow]; congr 1; ring
  have hTal_bd : C₀ * τ ^ (1 / (K₀ : ℝ)) ≤ 1 / (2 * Q) := by
    rw [hτ_eq]
    have hK₀_ne : (K₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_inv : ((1 / (2 * C₀' * Q)) ^ K₀) ^ (1 / (K₀ : ℝ)) = 1 / (2 * C₀' * Q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hK₀_ne,
        Real.rpow_one]
    rw [hpow_inv]
    calc
      C₀ * (1 / (2 * C₀' * Q)) ≤ C₀' * (1 / (2 * C₀' * Q)) :=
          mul_le_mul_of_nonneg_right hC₀_le (by positivity)
      _ = 1 / (2 * Q) := by field_simp
  set M : ℕ := Nat.ceil (4 / (ε' * τ)) + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_pos_nat : 0 < M := Nat.succ_pos _
  set β : ℝ := ε' / (M : ℝ)
  have hM_ge : 4 / (ε' * τ) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have hM_le : (M : ℝ) ≤ (576 * τ_c + 2) * D ^ (2 + 256 * K₀) := by
    have hceil : (M : ℝ) < 4 / (ε' * τ) + 2 := by
      have := Nat.ceil_lt_add_one (a := 4 / (ε' * τ)) (by positivity)
      push_cast [M]
      linarith
    have hinv_e' : 1 / ε' ≤ 144 * D ^ 2 := by
      rw [div_le_iff₀ hε'_pos]
      have hmul := mul_le_mul_of_nonneg_right hε'_ge (by positivity : 0 ≤ 144 * D ^ 2)
      rw [div_mul_cancel₀ _ (by positivity), mul_comm] at hmul
      exact hmul
    have hprod : 4 / (ε' * τ) ≤ 576 * τ_c * D ^ (2 + 256 * K₀) := by
      calc
        4 / (ε' * τ) = 4 * (1 / ε') * (τ_c * D ^ (256 * K₀)) := by
            dsimp only [τ]; field_simp
        _ ≤ 4 * (144 * D ^ 2) * (τ_c * D ^ (256 * K₀)) := by
            refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 576 * τ_c * D ^ (2 + 256 * K₀) := by rw [pow_add]; ring
    have h1D : 1 ≤ D ^ (2 + 256 * K₀) := one_le_pow₀ hD1
    nlinarith
  have hι_le_step : ι_goal ≤ ε' * β ^ 2 * τ / 4 := by
    have hβ_ge : 1 / (144 * (576 * τ_c + 2) * D ^ (4 + 256 * K₀)) ≤ β := by
      have hdiv := div_le_div₀ (by positivity) hε'_ge hM_pos hM_le
      change _ ≤ β at hdiv
      refine le_trans ?_ hdiv
      refine le_of_eq ?_
      have hpow : D ^ (4 + 256 * K₀) = D ^ 2 * D ^ (2 + 256 * K₀) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp
    have hβ_sq : (1 / (144 * (576 * τ_c + 2) * D ^ (4 + 256 * K₀))) ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (by positivity) hβ_ge 2
    have hmain := mul_le_mul (mul_le_mul hε'_ge hβ_sq (by positivity) (by positivity))
      le_rfl hτ_pos.le (by positivity)
    have hdiv4 := div_le_div_of_nonneg_right hmain (by norm_num : (0 : ℝ) ≤ 4)
    refine le_trans ?_ hdiv4
    refine le_of_eq ?_
    rw [hι_goal, hC_ι]
    dsimp only [τ]
    have hpow_eq : D ^ (10 + 768 * K₀) =
        D ^ 2 * (D ^ (4 + 256 * K₀)) ^ 2 * D ^ (256 * K₀) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [hpow_eq]
    field_simp
  rw [hQ] at hQ_pos hTal_bd hfc_bd
  exact ⟨hε'_pos, hQ_pos, hτ_pos, hM_pos, hM_pos_nat, hM_ge, hTal_bd, hι_le_step, hfc_bd⟩

private theorem high_influence_of_talagrandLInfty {C₀ : ℝ} {K₀ : ℕ}
    (_hC₀ : 0 < C₀) (hK₀ : 1 ≤ K₀)
    (hTal : ∀ {m : ℕ}, 0 < m → ∀ (X Y : Finset (BitString m)), X.Nonempty → Y.Nonempty →
      ∀ {τ : ℝ}, 0 < τ → (∀ i : Fin m, infSet X i ≤ τ) → (∀ i : Fin m, infSet Y i ≤ τ) →
        ∃ x ∈ X, lInftyDistConv x Y ≤ C₀ * τ ^ (1 / (K₀ : ℝ))) :
    let C₀' : ℝ := max C₀ 1
    let Q_c : ℝ := 84934656 * 16777220 ^ 16 * 144 ^ 4 + 1
    let τ_c : ℝ := (2 * C₀' * Q_c) ^ K₀
    let C_ι : ℝ := 4 * 144 ^ 3 * (576 * τ_c + 2) ^ 2 * τ_c
    ∀ {n d : ℕ} {h : BitString n → ℝ}, IsBoundedCube h → HasDegreeLe h d →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ε ^ 2 / 4 < cubeVar h →
      ∃ i : Fin n,
        1 / (C_ι * ((d : ℝ) + 1 / ε + 1) ^ (10 + 768 * K₀)) ≤ influence i h := by
  dsimp only
  obtain ⟨C₀', hC₀'⟩ : ∃ C₀' : ℝ, C₀' = max C₀ 1 := ⟨_, rfl⟩
  obtain ⟨Q_c, hQ_c⟩ : ∃ Q_c : ℝ, Q_c = 84934656 * 16777220 ^ 16 * 144 ^ 4 + 1 := ⟨_, rfl⟩
  obtain ⟨τ_c, hτ_c⟩ : ∃ τ_c : ℝ, τ_c = (2 * C₀' * Q_c) ^ K₀ := ⟨_, rfl⟩
  obtain ⟨C_ι, hC_ι⟩ : ∃ C_ι : ℝ, C_ι = 4 * 144 ^ 3 * (576 * τ_c + 2) ^ 2 * τ_c := ⟨_, rfl⟩
  have hC₀'_ge1 : 1 ≤ C₀' := hC₀' ▸ le_max_right C₀ 1
  have hC₀_le : C₀ ≤ C₀' := hC₀' ▸ le_max_left C₀ 1
  have hQc_ge1 : 1 ≤ Q_c := by rw [hQ_c]; norm_num
  have hτc_ge1 : 1 ≤ τ_c := by rw [hτ_c]; exact one_le_pow₀ (by nlinarith)
  intro n d h hh_bd hh_deg ε hε hε_lt1 hvar
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d : ℝ) + 1 / ε + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  have hd_le_D : (d : ℝ) ≤ D := by
    rw [hD]
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  have heinv_le_D : 1 / ε ≤ D := by
    rw [hD]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε ^ 2 / 32 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hδ_lt1 : δ < 1 := by
    have hsq : ε ^ 2 < 1 := by nlinarith
    rw [hδ]
    linarith
  obtain ⟨hg_dep, hg_bd, hg_deg, hJ_card, hL2, hinf_le⟩ := dfko_junta_approx hh_bd hh_deg hδ_pos
  have hδ₀_eq : min δ 1 = δ := min_eq_left hδ_lt1.le
  rw [hδ₀_eq] at hg_dep hg_bd hg_deg hJ_card hL2 hinf_le
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℝ, d₁ = max (d : ℝ) 1 := ⟨_, rfl⟩
  obtain ⟨τ_dfko, hτ_dfko⟩ : ∃ τ_dfko : ℝ, τ_dfko = δ ^ 3 / (256 * d₁ ^ 8 * (9 : ℝ) ^ d) :=
    ⟨_, rfl⟩
  have hd₁_le_D : d₁ ≤ D := hd₁ ▸ max_le hd_le_D hD1
  let J : Finset (Fin n) := Finset.univ.filter fun i =>
    δ ^ 3 / (256 * max (d : ℝ) 1 ^ 8 * (9 : ℝ) ^ d) ≤ influence i h
  let g : BitString n → ℝ := fun x => 𝔼 z : BitString n, h (J.piecewise x z)
  have hJ_card' : (#J : ℝ) ≤ (d : ℝ) / τ_dfko := by
    simpa only [J, hd₁, hτ_dfko] using hJ_card
  have hcubeVar_g : ε ^ 2 / 16 < cubeVar g := by
    have hmean_le : cubeVar h ≤ 𝔼 x : BitString n, (h x - 𝔼 y : BitString n, g y) ^ 2 :=
      expect_sq_sub_mean_le h (𝔼 y : BitString n, g y)
    have hpt : ∀ x : BitString n,
        (h x - 𝔼 y : BitString n, g y) ^ 2 ≤
          2 * (h x - g x) ^ 2 + 2 * (g x - 𝔼 y : BitString n, g y) ^ 2 := by
      intro x
      have : 0 ≤ (h x - g x - (g x - 𝔼 y : BitString n, g y)) ^ 2 := sq_nonneg _
      linarith
    have h1 : 𝔼 x : BitString n, (h x - 𝔼 y : BitString n, g y) ^ 2 ≤
        𝔼 x : BitString n, (2 * (h x - g x) ^ 2 + 2 * (g x - 𝔼 y : BitString n, g y) ^ 2) :=
      Finset.expect_le_expect fun x _ => hpt x
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect] at h1
    change 𝔼 x : BitString n, (h x - 𝔼 y : BitString n, g y) ^ 2 ≤
      2 * (𝔼 x : BitString n, (h x - g x) ^ 2) + 2 * cubeVar g at h1
    have h2 : cubeVar h ≤ 2 * (𝔼 x : BitString n, (h x - g x) ^ 2) + 2 * cubeVar g :=
      hmean_le.trans h1
    have hL2' : 𝔼 x : BitString n, (h x - g x) ^ 2 ≤ ε ^ 2 / 32 := by
      simpa only [g, hδ] using hL2
    linarith
  obtain ⟨g', hg'_bd, hg'_deg, hvar_g', hinf_g'⟩ := junta_compress J hg_dep hg_bd hg_deg
  have hvar_g'_gt : ε ^ 2 / 16 < cubeVar g' := hvar_g'.symm ▸ hcubeVar_g
  obtain ⟨ι_goal, hι_goal⟩ : ∃ ι_goal : ℝ, ι_goal = 1 / (C_ι * D ^ (10 + 768 * K₀)) :=
    ⟨_, rfl⟩
  have hι_le_eps : ι_goal ≤ ε ^ 2 / 16 := by
    have hden : 16 * (1 / ε) ^ 2 ≤ C_ι * D ^ (10 + 768 * K₀) := by
      have h2 : (1 / ε) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) heinv_le_D 2
      have hDpow : D ^ 2 ≤ D ^ (10 + 768 * K₀) := pow_le_pow_right₀ hD1 (by omega)
      have hC_ge16 : 16 ≤ C_ι := by
        rw [hC_ι]
        have h1 : 1 ≤ (576 * τ_c + 2 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      nlinarith [sq_nonneg (1 / ε), sq_nonneg D]
    have hrecip : 1 / (C_ι * D ^ (10 + 768 * K₀)) ≤ 1 / (16 * (1 / ε) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    rw [hι_goal]
    refine hrecip.trans_eq ?_
    field_simp
  have hres : ∃ i : Fin n, ι_goal ≤ influence i h := by
    by_cases hm0 : #J = 0
    · exfalso
      have : Subsingleton (BitString #J) := by rw [hm0]; infer_instance
      have hconst : cubeVar g' = 0 := by
        rw [cubeVar_eq]
        have hpt : ∀ u : BitString #J, (g' u - 𝔼 y : BitString #J, g' y) ^ 2 = 0 := by
          intro u
          have hsum : 𝔼 y : BitString #J, g' y = g' u := by
            have : ∀ y : BitString #J, g' y = g' u := fun y => congrArg g' (Subsingleton.elim y u)
            simp_rw [this, Finset.expect_const Finset.univ_nonempty]
          rw [hsum, sub_self, zero_pow (by norm_num)]
        simp [hpt]
      linarith [sq_pos_of_pos hε]
    · by_cases hm1 : #J = 1
      · have hm_pos : 0 < #J := Nat.pos_of_ne_zero hm0
        let k0 : Fin #J := ⟨0, hm_pos⟩
        have hpoin : cubeVar g' ≤ totalInfluence g' := expect_sub_expect_sq_le_totalInfluence g'
        have htot : totalInfluence g' = influence k0 g' := by
          unfold totalInfluence
          have huniv : (Finset.univ : Finset (Fin #J)) = {k0} := by
            ext k
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            ext
            have := k.isLt
            omega
          rw [huniv, Finset.sum_singleton]
        obtain ⟨i, _, hi_eq⟩ := hinf_g' k0
        refine ⟨i, ?_⟩
        calc
          ι_goal ≤ ε ^ 2 / 16 := hι_le_eps
          _ ≤ cubeVar g' := hvar_g'_gt.le
          _ ≤ totalInfluence g' := hpoin
          _ = influence k0 g' := htot
          _ = influence i g := hi_eq
          _ ≤ influence i h := hinf_le i
      · have hm2 : 2 ≤ #J := by omega
        have hm_pos : 0 < #J := by omega
        obtain ⟨hε'_pos, hQ_pos, hτ_pos, hM_pos, hM_pos_nat, hM_ge, hTal_bd, hι_le_step,
            hfc_num⟩ := talagrand_hm2_params hC₀_le hC₀'_ge1 hQ_c hτ_c hC_ι hK₀ hε hD1 hd₁
            hd₁_le_D heinv_le_D hδ hτ_dfko hι_goal hm_pos hJ_card'
        set ε' : ℝ := ε ^ 2 / 144
        set Q : ℝ := Q_c * D ^ 256
        set τ : ℝ := 1 / (τ_c * D ^ (256 * K₀))
        set M : ℕ := Nat.ceil (4 / (ε' * τ)) + 1
        set β : ℝ := ε' / (M : ℝ)
        have hvar_9 : 9 * ε' ≤ cubeVar g' := by dsimp only [ε']; linarith
        have hfc_le : fcEps g' ε' ≤ Q :=
          (fcEps_le_of_degree hm2 hg'_bd hg'_deg hε'_pos).trans hfc_num
        by_contra hno
        push Not at hno
        have hinf_small : ∀ k : Fin #J, influence k g' ≤ ε' * β ^ 2 * τ / 4 := by
          intro k
          obtain ⟨i, _, hi⟩ := hinf_g' k
          exact ((hi ▸ hinf_le i).trans (hno i).le).trans hι_le_step
        exact band_partition_contradiction hTal hm_pos hg'_bd hε'_pos hQ_pos
          hτ_pos hM_pos hM_pos_nat hM_ge hvar_9 hfc_le hTal_bd hinf_small
  rcases hres with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  simpa only [← hC_ι, ← hτ_c, ← hQ_c, ← hC₀', ← hD, ← hι_goal] using hi

private theorem exists_tree_totalInfluence_step {n d : ℕ} (f : BitString n → ℝ)
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {ε ι₀ : ℝ} (hε : 0 < ε) (hι₀ : 0 < ι₀)
    (hstep : ∀ (g : BitString n → ℝ), IsBoundedCube g → HasDegreeLe g d →
      ε ^ 2 / 4 < cubeVar g → ∃ i : Fin n, ι₀ ≤ influence i g) :
    ∀ (R : ℕ) (P : Finset (Fin n)) (a : BitString n),
      ∃ T : DecisionTree (Fin n) ℝ,
        T.depth ≤ R ∧
        ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
          (𝔼 y : BitString n,
            |restrictFn f P a y - T.eval (projSubcube P a y)|) ≤ ε / 2 + p ∧
          (R : ℝ) * ι₀ * p ≤ totalInfluence (restrictFn f P a) := by
  classical
  intro R
  induction R with
  | zero =>
    intro P a
    refine ⟨DecisionTree.leaf (𝔼 y : BitString n, restrictFn f P a y), le_rfl, 1, zero_le_one,
      le_rfl, ?_, ?_⟩
    · have h0 : 0 ≤ 𝔼 y : BitString n, restrictFn f P a y :=
        Finset.expect_nonneg fun y _ => (restrictFn_isBoundedCube hf P a y).1
      have h1 : 𝔼 y : BitString n, restrictFn f P a y ≤ 1 :=
        Finset.expect_le Finset.univ_nonempty fun y _ => (restrictFn_isBoundedCube hf P a y).2
      have hle : 𝔼 y : BitString n,
          |restrictFn f P a y - 𝔼 z : BitString n, restrictFn f P a z| ≤ 1 := by
        refine Finset.expect_le Finset.univ_nonempty fun y _ => abs_le.mpr ⟨?_, ?_⟩
        · linarith [(restrictFn_isBoundedCube hf P a y).1]
        · linarith [(restrictFn_isBoundedCube hf P a y).2]
      simp_rw [DecisionTree.eval_leaf]
      linarith
    · simpa using totalInfluence_nonneg (restrictFn f P a)
  | succ R ih =>
    intro P a
    set g : BitString n → ℝ := restrictFn f P a
    have hg_bd : IsBoundedCube g := restrictFn_isBoundedCube hf P a
    have hg_deg : HasDegreeLe g d := restrictFn_hasDegreeLe hdeg P a
    by_cases hvar : cubeVar g ≤ ε ^ 2 / 4
    · refine ⟨DecisionTree.leaf (𝔼 y : BitString n, g y), by simp, 0, le_rfl, zero_le_one,
        ?_, ?_⟩
      · have hrt : Real.sqrt (cubeVar g) ≤ ε / 2 := by
          have hsq : Real.sqrt (cubeVar g) ≤ Real.sqrt ((ε / 2) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by positivity)] at hsq
        have hcs : (𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z|) ^ 2 ≤ cubeVar g := by
          set μ := 𝔼 z : BitString n, g z
          have h0 : 0 ≤ 𝔼 y : BitString n, (|g y - μ| - 𝔼 w : BitString n, |g w - μ|) ^ 2 :=
            Finset.expect_nonneg fun _ _ => sq_nonneg _
          set ν := 𝔼 w : BitString n, |g w - μ|
          have hexp : (𝔼 y : BitString n, (|g y - μ| - ν) ^ 2) = cubeVar g - ν ^ 2 := by
            have hsub : ∀ y : BitString n, (|g y - μ| - ν) ^ 2 =
                (g y - μ) ^ 2 - 2 * ν * |g y - μ| + ν ^ 2 := fun y => by
              rw [sub_sq, sq_abs]
              ring
            simp_rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib,
              ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
            change cubeVar g - 2 * ν * ν + ν ^ 2 = cubeVar g - ν ^ 2
            ring
          linarith
        have hnonneg : 0 ≤ 𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z| :=
          Finset.expect_nonneg fun _ _ => abs_nonneg _
        have herr := (by simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hcs :
          𝔼 y : BitString n, |g y - 𝔼 z : BitString n, g z| ≤ Real.sqrt (cubeVar g)).trans hrt
        simpa [DecisionTree.eval] using herr
      · simpa using totalInfluence_nonneg g
    · have hvar_gt : ε ^ 2 / 4 < cubeVar g := lt_of_not_ge hvar
      obtain ⟨i, hi_inf⟩ := hstep g hg_bd hg_deg hvar_gt
      have hiP : i ∉ P := by
        intro himem
        have h0 := influence_restrictFn_eq_zero_of_mem f P a himem
        change influence i g = 0 at h0
        linarith
      obtain ⟨T0, hT0_d, p0, hp0_0, hp0_1, herr0, hpot0⟩ :=
        ih (insert i P) (Function.update a i false)
      obtain ⟨T1, hT1_d, p1, hp1_0, hp1_1, herr1, hpot1⟩ :=
        ih (insert i P) (Function.update a i true)
      let T := DecisionTree.node i T0 T1
      have hT_d : T.depth ≤ R + 1 := by
        simp only [T, DecisionTree.depth]
        omega
      let p : ℝ := (p0 + p1) / 2
      have hp_0 : 0 ≤ p := by dsimp only [p]; linarith
      have hp_1 : p ≤ 1 := by dsimp only [p]; linarith
      have hrf_upd : ∀ (b : Bool) (y : BitString n),
          restrictFn f (insert i P) (Function.update a i b) y = g (Function.update y i b) := by
        intro b y
        dsimp only [g]
        rw [restrictFn_apply, restrictFn_apply]
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji; simp [projSubcube_apply, hiP]
        · by_cases hjP : j ∈ P <;> simp [projSubcube_apply, hjP, hji]
      have hproj_upd : ∀ (b : Bool) (y : BitString n),
          projSubcube P a (Function.update y i b) =
            projSubcube (insert i P) (Function.update a i b) y := by
        intro b y
        funext j
        by_cases hji : j = i
        · subst hji; simp [projSubcube_apply, hiP]
        · by_cases hjP : j ∈ P <;> simp [projSubcube_apply, hjP, hji]
      have herr : (𝔼 y : BitString n, |g y - T.eval (projSubcube P a y)|) ≤ ε / 2 + p := by
        rw [expect_update_half (fun y => |g y - T.eval (projSubcube P a y)|) i]
        have heval0 : ∀ y : BitString n,
            T.eval (projSubcube P a (Function.update y i false)) =
              T0.eval (projSubcube (insert i P) (Function.update a i false) y) := by
          intro y
          have hbit : projSubcube P a (Function.update y i false) i = false := by
            simp [hiP]
          dsimp only [T]
          rw [DecisionTree.eval, hbit, hproj_upd false y]
          simp
        have heval1 : ∀ y : BitString n,
            T.eval (projSubcube P a (Function.update y i true)) =
              T1.eval (projSubcube (insert i P) (Function.update a i true) y) := by
          intro y
          have hbit : projSubcube P a (Function.update y i true) i = true := by
            simp [hiP]
          dsimp only [T]
          rw [DecisionTree.eval, hbit, hproj_upd true y]
          simp
        have hsum0 : (𝔼 y : BitString n, |g (Function.update y i false) -
            T.eval (projSubcube P a (Function.update y i false))|) ≤ ε / 2 + p0 := by
          refine (Finset.expect_congr rfl fun y _ => ?_).trans_le herr0
          rw [heval0 y, hrf_upd false y]
        have hsum1 : (𝔼 y : BitString n, |g (Function.update y i true) -
            T.eval (projSubcube P a (Function.update y i true))|) ≤ ε / 2 + p1 := by
          refine (Finset.expect_congr rfl fun y _ => ?_).trans_le herr1
          rw [heval1 y, hrf_upd true y]
        dsimp only [p]
        linarith
      have hhalf := half_sum_totalInfluence_update g i
      have htot0 : totalInfluence (restrictFn f (insert i P) (Function.update a i false)) =
          totalInfluence (fun y => g (Function.update y i false)) := by
        congr 1; funext y; exact hrf_upd false y
      have htot1 : totalInfluence (restrictFn f (insert i P) (Function.update a i true)) =
          totalInfluence (fun y => g (Function.update y i true)) := by
        congr 1; funext y; exact hrf_upd true y
      rw [htot0] at hpot0
      rw [htot1] at hpot1
      have hpot : ((R + 1 : ℕ) : ℝ) * ι₀ * p ≤ totalInfluence g := by
        have h1 : (R : ℝ) * ι₀ * p ≤ (totalInfluence (fun y => g (Function.update y i false)) +
            totalInfluence (fun y => g (Function.update y i true))) / 2 := by
          dsimp only [p]
          linarith
        have h2 : ι₀ * p ≤ influence i g := (mul_le_of_le_one_right hι₀.le hp_1).trans hi_inf
        push_cast
        linarith
      exact ⟨T, hT_d, p, hp_0, hp_1, herr, hpot⟩

/-- **Claim 38 (main implication)**: Conjecture 37 (Talagrand's `L_∞` inequality) implies
Conjecture 1 (Aaronson–Ambainis). -/
theorem talagrandLInfty_implies_aaronsonAmbainis :
    TalagrandLInftyConjecture → AaronsonAmbainisConjecture := by
  rintro ⟨C₀, K₀, hC₀, hK₀, hTal⟩
  let C₀' : ℝ := max C₀ 1
  let Q_c : ℝ := 84934656 * 16777220 ^ 16 * 144 ^ 4 + 1
  let τ_c : ℝ := (2 * C₀' * Q_c) ^ K₀
  let C_ι : ℝ := 4 * 144 ^ 3 * (576 * τ_c + 2) ^ 2 * τ_c
  let C : ℝ := 2 * C_ι + 1
  let K : ℕ := 12 + 768 * K₀
  have hC₀'_ge1 : 1 ≤ C₀' := le_max_right _ _
  have hQc_ge1 : 1 ≤ Q_c := by norm_num [Q_c]
  have hτc_ge1 : 1 ≤ τ_c := one_le_pow₀ (by nlinarith)
  have hCι_pos : 0 < C_ι := by positivity
  refine ⟨C, K, by positivity, fun {n d} f hf hdeg {ε} hε => ?_⟩
  by_cases hε1 : 1 ≤ ε
  · refine ⟨DecisionTree.leaf 0, ?_, ?_⟩
    · simp only [DecisionTree.depth_leaf, Nat.cast_zero]
      positivity
    · refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
      rw [DecisionTree.eval_leaf, sub_zero, abs_of_nonneg (hf x).1]
      exact (hf x).2.trans hε1
  · have hε_lt1 : ε < 1 := lt_of_not_ge hε1
    set D : ℝ := (d : ℝ) + 1 / ε + 1
    have hD1 : 1 ≤ D := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have : (0 : ℝ) < 1 / ε := by positivity
      linarith
    have hd_le_D : (d : ℝ) ≤ D := by
      have : (0 : ℝ) < 1 / ε := by positivity
      linarith
    have heinv_le_D : 1 / ε ≤ D := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    set ι₀ : ℝ := 1 / (C_ι * D ^ (10 + 768 * K₀))
    have hι₀_pos : 0 < ι₀ := by positivity
    have hstep : ∀ (g : BitString n → ℝ), IsBoundedCube g → HasDegreeLe g d →
        ε ^ 2 / 4 < cubeVar g → ∃ i : Fin n, ι₀ ≤ influence i g :=
      fun g hg_bd hg_deg hvar =>
        high_influence_of_talagrandLInfty hC₀ hK₀ hTal hg_bd hg_deg hε hε_lt1 hvar
    set d₁ : ℝ := max (d : ℝ) 1
    have hd₁_ge1 : 1 ≤ d₁ := le_max_right _ _
    set R : ℕ := Nat.ceil (2 * d₁ / (ε * ι₀))
    have hR_ge : 2 * d₁ / (ε * ι₀) ≤ (R : ℝ) := Nat.le_ceil _
    have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR_ge
    obtain ⟨T, hT_depth, p, _, _, herr, hpot⟩ :=
      exists_tree_totalInfluence_step f hf hdeg hε hι₀_pos hstep R ∅ (fun _ => false)
    have hproj : ∀ y : BitString n, projSubcube (∅ : Finset (Fin n)) (fun _ => false) y = y := by
      intro y; funext i; simp [projSubcube_apply]
    have hrf : restrictFn f ∅ (fun _ => false) = f := by
      funext y; rw [restrictFn_apply, hproj]
    simp_rw [hproj, hrf] at herr hpot
    have htot_bd : totalInfluence f ≤ d₁ :=
      (totalInfluence_le_degree hf hdeg).trans (le_max_left _ _)
    have hp_le : p ≤ ε / 2 := by
      have hmul_pos : 0 < (R : ℝ) * ι₀ := by positivity
      have hstep' : (R : ℝ) * ι₀ * p ≤ (R : ℝ) * ι₀ * (ε / 2) := by
        calc
          (R : ℝ) * ι₀ * p ≤ totalInfluence f := hpot
          _ ≤ d₁ := htot_bd
          _ = (2 * d₁ / (ε * ι₀)) * ι₀ * (ε / 2) := by field_simp
          _ ≤ (R : ℝ) * ι₀ * (ε / 2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hR_ge (by positivity)) (by positivity)
      exact le_of_mul_le_mul_left hstep' hmul_pos
    refine ⟨T, ?_, by linarith⟩
    have hR_ub : (R : ℝ) ≤ C * D ^ K := by
      have hceil_lt : (R : ℝ) < 2 * d₁ / (ε * ι₀) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hd₁_le_D : d₁ ≤ D := max_le hd_le_D hD1
      have h1 : d₁ * (1 / ε) ≤ D * D :=
        mul_le_mul hd₁_le_D heinv_le_D (by positivity) (by positivity)
      have hprod : 2 * d₁ / (ε * ι₀) ≤ 2 * C_ι * D ^ K := by
        calc
          2 * d₁ / (ε * ι₀) = 2 * C_ι * (d₁ * (1 / ε)) * D ^ (10 + 768 * K₀) := by
              dsimp only [ι₀]; field_simp
          _ ≤ 2 * C_ι * (D * D) * D ^ (10 + 768 * K₀) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
          _ = 2 * C_ι * D ^ K := by
              have hDK : D ^ K = (D * D) * D ^ (10 + 768 * K₀) := by
                dsimp only [K]
                rw [show (12 + 768 * K₀) = 2 + (10 + 768 * K₀) by ring, pow_add, sq]
              rw [hDK]
              ring
      have h1D : (1 : ℝ) ≤ D ^ K := one_le_pow₀ hD1
      dsimp only [C]
      nlinarith
    exact (Nat.cast_le.mpr hT_depth).trans hR_ub

/-- **Claim 38 (corollary via Claim 33)**: Conjecture 37 (Talagrand's `L_∞` inequality) also
implies Conjecture 32 (small-coalition variance formulation). -/
theorem talagrandLInfty_implies_smallCoalition :
    TalagrandLInftyConjecture → SmallCoalitionConjecture :=
  aaronsonAmbainis_implies_smallCoalition ∘ talagrandLInfty_implies_aaronsonAmbainis

/-! ## Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness (`n = 4`, degree-2 bounded polynomial `x_0 x_1`):
verifies `IsBoundedCube`, `HasDegreeLe`, positive `cubeVar`, `example34_subcubes`,
and `example35_hamming_balls` jointly without vacuity. -/
theorem witness_intended_domain :
    let f : BitString 4 → ℝ := fun x => bitVal ℝ (x 0) * bitVal ℝ (x 1)
    IsBoundedCube f ∧ HasDegreeLe f 2 ∧ 0 < cubeVar f ∧
      (hammingBallLow 4).Nonempty ∧ (hammingBallHigh 4).Nonempty := by
  dsimp only
  let f : BitString 4 → ℝ := fun x => bitVal ℝ (x 0) * bitVal ℝ (x 1)
  have hf : IsBoundedCube f := fun x => by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [f, bitVal, hx0, hx1]
  have hdeg : HasDegreeLe f 2 := by
    have hmon : f = monomial ℝ ({0, 1} : Finset (Fin 4)) := by
      funext x
      simp [f, monomial]
    rw [hmon]
    exact monomial_mem_lowDegree (by decide)
  have hvar : 0 < cubeVar f := by
    have hcard_filt : #(Finset.univ.filter fun x : BitString 4 => x 0 = true ∧ x 1 = true) = 4 := by
      decide
    have hsum : ∑ x : BitString 4, f x = 4 := by
      have hpt : ∀ x : BitString 4,
          f x = if x 0 = true ∧ x 1 = true then (1 : ℝ) else 0 := by
        intro x
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [f, bitVal, hx0, hx1]
      rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_boole, hcard_filt]
      norm_num
    have hcard_u : (#(Finset.univ : Finset (BitString 4)) : ℝ) = 16 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hmean : 𝔼 x : BitString 4, f x = 1 / 4 := by
      rw [Finset.expect_eq_sum_div_card, hsum, hcard_u]
      norm_num
    have hpos_pt : (f (fun _ => true) - 𝔼 y : BitString 4, f y) ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [hmean]
      simp [f, bitVal]
      norm_num
    have hsingle : ((f (fun _ => true) - 𝔼 y : BitString 4, f y) ^ 2) / 16 ≤ cubeVar f := by
      rw [cubeVar_eq]
      rw [Finset.expect_eq_sum_div_card (s := Finset.univ)
          (f := fun x : BitString 4 => (f x - 𝔼 y : BitString 4, f y) ^ 2),
        hcard_u]
      have hle : (f (fun _ => true) - 𝔼 y : BitString 4, f y) ^ 2 ≤
          ∑ x : BitString 4, (f x - 𝔼 y : BitString 4, f y) ^ 2 :=
        Finset.single_le_sum (fun x _ => sq_nonneg (f x - 𝔼 y : BitString 4, f y))
          (Finset.mem_univ (fun _ => true))
      linarith
    rw [hpos_pt] at hsingle
    linarith
  obtain ⟨hXne, hYne, _⟩ := example34_subcubes (n := 4) (by norm_num)
  obtain ⟨hXLne, hYLne, _⟩ := example35_hamming_balls (n := 4) (by norm_num)
  exact ⟨hf, hdeg, hvar, hXLne, hYLne⟩

end Papers.lipics_itcs_2023_84
