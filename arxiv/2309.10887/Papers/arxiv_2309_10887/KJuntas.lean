module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.UpperBound
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Application to Quantum PAC Learning of `k`-Juntas

This module formalizes Section 7 (`sec:k-junta`) of *Provable Advantage in Quantum PAC Learning*
(`arXiv:2309.10887`):

## Main definitions

* `Papers.arxiv_2309_10887.IsKJunta`: a Boolean function `f : (Fin n → Bool) → Bool` depending
  only on a subset `S ⊆ Fin n` of at most `k` coordinates.
* `Papers.arxiv_2309_10887.kJuntaClass`: the concept class of all `k`-juntas on `n` bits.

## Main results

* `Papers.arxiv_2309_10887.two_pow_le_ncard_of_setShatters` and
  `Papers.arxiv_2309_10887.ncard_le_card_pow_add_one_of_vcDim`: equation `(677)`
  (`2^d ≤ |C| ≤ |X|^d + 1`) via shattering and Sauer's lemma.
* `Papers.arxiv_2309_10887.ncard_kJuntaClass_le`: equation `(681)`,
  `|C_{n,k}| ≤ C(n, k) * 2^(2^k)` for `k ≤ n`.
* `Papers.arxiv_2309_10887.vcDim_kJuntaClass_le`: equation `(685)`,
  `vcDim C_{n,k} ≤ log₂ C(n, k) + 2^k ≤ k * log₂ (e n / k) + 2^k` for `1 ≤ k ≤ n`.
* `Papers.arxiv_2309_10887.quantum_pac_upper_bound_kJunta`: equation `(689)`, proving that
  `k`-juntas on `n` bits are `(ε, δ)`-quantum PAC learnable under arbitrary distributions in
  `O((1 / √ε) * (k log (n / k) + 2^k + log (1 / δ)) * log⁹ (1 / ε))` oracle queries (and in fact
  with `log³ (1 / ε)`).
-/

public section

namespace Papers.arxiv_2309_10887

open Finset Cslib.MachineLearning.PACLearning

/-! ### Cardinality vs. VC dimension (Sauer's lemma, eq. `(677)`) -/

section SauerBounds

/-- Lower bound of equation `(677)`: if `C` shatters a finite set `W`, then `2 ^ W.card ≤ C.ncard`.
-/
theorem two_pow_le_ncard_of_setShatters {X : Type*} [Finite X] {C : ConceptClass X Bool}
    {W : Finset X} (hW : SetShatters C (W : Set X)) :
    2 ^ W.card ≤ C.ncard := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let f : C → (W → Bool) := fun c x => c.1 x.1
  have hsurj : Function.Surjective f := by
    intro g
    let U : Set X := {x | ∃ hx : x ∈ W, g ⟨x, hx⟩ = true}
    have hUW : U ⊆ (W : Set X) := fun x ⟨hx, _⟩ => hx
    obtain ⟨c, hcC, hcU⟩ := hW U hUW
    refine ⟨⟨c, hcC⟩, ?_⟩
    funext ⟨x, hx⟩
    have hiff : x ∈ c ⁻¹' {true} ∩ (W : Set X) ↔ x ∈ U := by rw [hcU]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_coe,
      U, Set.mem_ofPred_eq] at hiff
    change c x = g ⟨x, hx⟩
    cases hgx : g ⟨x, hx⟩
    · cases hcx : c x
      · rfl
      · obtain ⟨_, htrue⟩ := hiff.mp ⟨hcx, hx⟩
        simp [hgx] at htrue
    · exact (hiff.mpr ⟨hx, hgx⟩).1
  have hcard_le : Fintype.card (W → Bool) ≤ Fintype.card C :=
    Fintype.card_le_of_surjective f hsurj
  have hncard : C.ncard = Fintype.card C :=
    (Set.ncard_eq_toFinset_card' C).trans (Set.toFinset_card C)
  rw [hncard]
  simpa [Fintype.card_pi, Fintype.card_bool] using hcard_le

/-- Elementary binomial-sum bound: `∑ i ∈ range (d + 1), m.choose i ≤ m ^ d + 1` for all `m ≥ 1`
and `d : ℕ`. -/
private theorem sum_choose_le_pow_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, ∑ i ∈ range (d + 1), m.choose i ≤ m ^ d + 1 := by
  intro d
  by_cases hm1 : m = 1
  · subst hm1
    induction d with
    | zero => simp
    | succ d ih =>
        rw [sum_range_succ, one_pow]
        cases d with
        | zero => simp
        | succ d =>
            rw [Nat.choose_eq_zero_of_lt (by omega), add_zero]
            simpa using ih
  · have hm2 : 2 ≤ m := by omega
    induction d with
    | zero => simp
    | succ d ih =>
        cases d with
        | zero => simp [sum_range_succ]; omega
        | succ k =>
            rw [sum_range_succ]
            have hchoose : 2 * m.choose (k + 2) ≤ m ^ (k + 2) := by
              have hfact : 2 ≤ (k + 2).factorial := by
                have h2 : (2 : ℕ).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
                simpa using h2
              have hdesc : (k + 2).factorial * m.choose (k + 2) ≤ m ^ (k + 2) := by
                rw [← Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.descFactorial_le_pow m (k + 2)
              exact (Nat.mul_le_mul_right _ hfact).trans hdesc
            have hpow_step : m ^ (k + 2) ≤ 2 * (m ^ (k + 2) - m ^ (k + 1)) := by
              have hmul : 2 * m ^ (k + 1) ≤ m ^ (k + 2) := by
                conv_rhs => rw [pow_succ']
                exact Nat.mul_le_mul_right (m ^ (k + 1)) hm2
              omega
            have hle_diff : m.choose (k + 2) ≤ m ^ (k + 2) - m ^ (k + 1) := by omega
            have hmono : m ^ (k + 1) ≤ m ^ (k + 2) := Nat.pow_le_pow_right hm (by omega)
            have hih : ∑ i ∈ range (k + 2), m.choose i ≤ m ^ (k + 1) + 1 := ih
            change ∑ i ∈ range (k + 2), m.choose i + m.choose (k + 2) ≤ m ^ (k + 2) + 1
            omega

/-- Upper bound of equation `(677)` (Sauer's lemma): on a nonempty finite domain `X`, if every
shattered set of `C` has size at most `d`, then `C.ncard ≤ (Fintype.card X) ^ d + 1`. -/
theorem ncard_le_card_pow_add_one_of_vcDim {X : Type*} [Fintype X] [Nonempty X]
    {C : ConceptClass X Bool} {d : ℕ}
    (hC : ∀ W : Finset X, SetShatters C (W : Set X) → W.card ≤ d) :
    C.ncard ≤ Fintype.card X ^ d + 1 := by
  classical
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  have hcard_eq : C.ncard = (restriction C e).ncard := by
    have hinj : Set.InjOn (fun (c : X → Bool) (i : Fin (Fintype.card X)) => c (e i)) C := by
      intro c₁ _ c₂ _ h
      funext x
      have := congrFun h (e.symm x)
      simpa using this
    have himg : (fun (c : X → Bool) (i : Fin (Fintype.card X)) => c (e i)) '' C =
        restriction C e := by
      ext v
      simp only [Set.mem_image, mem_restriction]
      constructor
      · rintro ⟨c, hcC, rfl⟩; exact ⟨c, hcC, fun _ => rfl⟩
      · rintro ⟨c, hcC, hv⟩; exact ⟨c, hcC, funext hv⟩
    rw [← himg, Set.ncard_eq_toFinset_card' C, Set.ncard_eq_toFinset_card', Set.toFinset_image,
      Finset.card_image_of_injOn (by
        intro c₁ hc₁ c₂ hc₂ h
        exact hinj (Set.mem_toFinset.mp hc₁) (Set.mem_toFinset.mp hc₂) h)]
  rw [hcard_eq]
  have h1 := ncard_restriction_le_sum_choose hC e
  have h2 := sum_choose_le_pow_add_one (Fintype.card_pos (α := X)) d
  exact h1.trans h2

end SauerBounds

/-! ### `k`-Juntas: cardinality, VC dimension, and quantum PAC complexity -/

section KJuntaSection

/-- A Boolean function `f : (Fin n → Bool) → Bool` is a `k`-junta if it depends only on a subset
`S ⊆ Fin n` of at most `k` coordinates. -/
def IsKJunta {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y

/-- The concept class of all `k`-juntas on `{0, 1}^n`. -/
def kJuntaClass (n k : ℕ) : ConceptClass (Fin n → Bool) Bool :=
  {f | IsKJunta k f}

/-- **Equation `(681)`**: for `k ≤ n`, the number of `k`-juntas on `n` bits is at most
`n.choose k * 2 ^ (2 ^ k)`. -/
theorem ncard_kJuntaClass_le {n k : ℕ} (hk : k ≤ n) :
    (kJuntaClass n k).ncard ≤ n.choose k * 2 ^ (2 ^ k) := by
  classical
  let depOn (T : Finset (Fin n)) : Set ((Fin n → Bool) → Bool) :=
    {f | ∀ x y : Fin n → Bool, (∀ i ∈ T, x i = y i) → f x = f y}
  have hsub : kJuntaClass n k ⊆ ⋃ T ∈ powersetCard k (univ : Finset (Fin n)), depOn T := by
    intro f ⟨S, hScard, hSdep⟩
    have hle : k ≤ Fintype.card (Fin n) := by simpa using hk
    obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hScard hle
    refine Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ T, hTcard⟩) ?_
    intro x y hxy
    exact hSdep x y fun i hi => hxy i (hST hi)
  have hcard_dep : ∀ T ∈ powersetCard k (univ : Finset (Fin n)),
      (depOn T).ncard ≤ 2 ^ (2 ^ k) := by
    intro T hT
    have hTcard : T.card = k := (mem_powersetCard.mp hT).2
    let restrictT : depOn T → (T → Bool) → Bool := fun f a =>
      f.1 fun i => if hi : i ∈ T then a ⟨i, hi⟩ else false
    have hinj : Function.Injective restrictT := by
      intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
      apply Subtype.ext
      funext x
      change f₁ x = f₂ x
      have h1 := hf₁ x (fun i => if i ∈ T then x i else false) (fun i hi => by simp [hi])
      have h2 := hf₂ x (fun i => if i ∈ T then x i else false) (fun i hi => by simp [hi])
      have h3 := congrFun heq (fun i : T => x i.1)
      dsimp only [restrictT] at h3
      rw [h1, h2]
      convert h3 using 2 <;> (funext i; by_cases hi : i ∈ T <;> simp [hi])
    have hle := Fintype.card_le_of_injective restrictT hinj
    have hncard : (depOn T).ncard = Fintype.card (depOn T) :=
      (Set.ncard_eq_toFinset_card' (depOn T)).trans (Set.toFinset_card (depOn T))
    rw [hncard]
    calc Fintype.card (depOn T)
        ≤ Fintype.card ((T → Bool) → Bool) := hle
      _ = 2 ^ (2 ^ k) := by
          simp [Fintype.card_pi, Fintype.card_bool, hTcard]
  have hfin_union : (⋃ T ∈ powersetCard k (univ : Finset (Fin n)), depOn T).Finite :=
    Set.toFinite _
  have hmono : (kJuntaClass n k).ncard ≤
      (⋃ T ∈ powersetCard k (univ : Finset (Fin n)), depOn T).ncard :=
    Set.ncard_le_ncard hsub hfin_union
  have hunion : (⋃ T ∈ powersetCard k (univ : Finset (Fin n)), depOn T).ncard ≤
      ∑ T ∈ powersetCard k (univ : Finset (Fin n)), (depOn T).ncard := by
    induction (powersetCard k (univ : Finset (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert T s hTs ih =>
        have hins : (⋃ T_1 ∈ insert T s, depOn T_1) = depOn T ∪ ⋃ T_1 ∈ s, depOn T_1 := by
          ext f; simp
        rw [hins, sum_insert hTs]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hsum : ∑ T ∈ powersetCard k (univ : Finset (Fin n)), (depOn T).ncard ≤
      n.choose k * 2 ^ (2 ^ k) := by
    calc ∑ T ∈ powersetCard k (univ : Finset (Fin n)), (depOn T).ncard
        ≤ ∑ _T ∈ powersetCard k (univ : Finset (Fin n)), 2 ^ (2 ^ k) :=
          sum_le_sum fun T hT => hcard_dep T hT
      _ = (powersetCard k (univ : Finset (Fin n))).card * 2 ^ (2 ^ k) := by
          rw [sum_const, smul_eq_mul]
      _ = n.choose k * 2 ^ (2 ^ k) := by simp
  exact hmono.trans (hunion.trans hsum)

/-- **Equation `(685)`** (part 1): for `k ≤ n`, every shattered set `W` of `kJuntaClass n k`
satisfies `W.card ≤ log₂ (n.choose k) + 2 ^ k`. -/
theorem card_le_logb_choose_add_two_pow_of_shatters_kJunta {n k : ℕ} (hk : k ≤ n)
    {W : Finset (Fin n → Bool)} (hW : SetShatters (kJuntaClass n k) (W : Set (Fin n → Bool))) :
    (W.card : ℝ) ≤ Real.logb 2 (n.choose k) + (2 : ℝ) ^ k := by
  have hnat : 2 ^ W.card ≤ n.choose k * 2 ^ (2 ^ k) :=
    (two_pow_le_ncard_of_setShatters hW).trans (ncard_kJuntaClass_le hk)
  have hreal : ((2 : ℝ) ^ W.card) ≤ (n.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) := by
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    Real.logb_mul hch_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  push_cast at hlog
  exact hlog

/-- **Equation `(685)`** (full chain): for `1 ≤ k ≤ n`, every shattered set `W` of `kJuntaClass n k`
satisfies `W.card ≤ log₂ (n.choose k) + 2 ^ k ≤ k * log₂ (e * n / k) + 2 ^ k`. -/
theorem card_le_k_logb_add_two_pow_of_shatters_kJunta {n k : ℕ} (hk : k ≤ n)
    {W : Finset (Fin n → Bool)} (hW : SetShatters (kJuntaClass n k) (W : Set (Fin n → Bool))) :
    (W.card : ℝ) ≤ (k : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k := by
  have h1 := card_le_logb_choose_add_two_pow_of_shatters_kJunta hk hW
  have h2 := Cslib.logb_choose_le_mul_logb_exp_mul_div hk
  linarith

/-- VC-dimension bound for `k`-juntas (**Equation `(685)`**): `kJuntaClass n k` has finite VC
dimension bounded by `⌊k * log₂ (e * n / k) + 2 ^ k⌋₊`. -/
theorem vcDim_kJuntaClass_le {n k : ℕ} (hk : k ≤ n) :
    HasFiniteVCDim (kJuntaClass n k) ∧
      (Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) : ℝ) ≤
        (k : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k := by
  let D : ℕ := ⌊(k : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k⌋₊
  have hbound : ∀ W : Finset (Fin n → Bool),
      SetShatters (kJuntaClass n k) (W : Set (Fin n → Bool)) → W.card ≤ D := by
    intro W hW
    exact Nat.le_floor (card_le_k_logb_add_two_pow_of_shatters_kJunta hk hW)
  have hfin : HasFiniteVCDim (kJuntaClass n k) := hasFiniteVCDim_iff.mpr ⟨D, hbound⟩
  refine ⟨hfin, ?_⟩
  have hvc_le : Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) ≤ D := by
    let S : Set ℕ :=
      {m : ℕ | ∃ W : Finset (Fin n → Bool), W.card = m ∧ SetShatters (kJuntaClass n k) ↑W}
    change sSup S ≤ D
    by_cases hne : S.Nonempty
    · exact csSup_le hne fun m ⟨W, hWc, hW⟩ => hWc ▸ hbound W hW
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]
      exact Nat.zero_le D
  have hD_nn : 0 ≤ (k : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hnR : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
      have hge1 : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (k : ℝ) := by
        rw [one_le_div hkR]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hlog_nn : 0 ≤ Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) :=
        Real.logb_nonneg one_lt_two hge1
      positivity
  exact (Nat.cast_le.mpr hvc_le).trans (Nat.floor_le hD_nn)

/-- **Section 7 (`eqn:k_junta_ub`, eq. `(689)`)**: there exists a universal constant `C_junta > 0`
such that for all `1 ≤ k ≤ n`, `0 < ε ≤ 1/2`, and `0 < δ ≤ 1/2`, the class of `k`-juntas on
`{0, 1}^n` is `(ε, δ)`-quantum PAC learnable under arbitrary distributions using at most
`(C_junta / √ε) * (k * log (n / k) + 2^k + log (1 / δ)) * (log (1 / ε))⁹` oracle calls to `Q`
and `Q†`. -/
theorem quantum_pac_upper_bound_kJunta.{u} :
    ∃ C_junta : ℝ, 0 < C_junta ∧
      ∀ {Anc : Type u} [Fintype Anc] {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n)
        (inState : EuclideanSpace ℂ (((Fin n → Bool) × Bool) × Anc)) (_hin : ‖inState‖ = 1)
        {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2),
        ∃ (W : Type u) (_ : Fintype W) (T : ℕ)
          (alg : QuantumOracleCircuit (Fin n → Bool) Anc W ((Fin n → Bool) → Bool) T),
          (∀ anc0 : EuclideanSpace ℂ Anc, ‖anc0‖ = 1 →
            IsQuantumPACLearner (kJuntaClass n k) ε δ inState anc0 alg) ∧
          (T : ℝ) ≤ (C_junta / Real.sqrt ε) *
            ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k + Real.log (1 / δ)) *
            (Real.log (1 / ε)) ^ 9 := by
  obtain ⟨C_ub, hC_ub_pos, hC_ub⟩ := quantum_pac_upper_bound
  refine ⟨4 * C_ub, by positivity, fun {Anc} _ n k hk1 hkn inState hin ε δ hε0 hε1 hδ0 hδ1 => ?_⟩
  obtain ⟨hfin, hvc⟩ := vcDim_kJuntaClass_le hkn
  have hC : ∀ W : Finset (Fin n → Bool),
      SetShatters (kJuntaClass n k) (W : Set (Fin n → Bool)) →
        W.card ≤ Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) :=
    fun W hW => le_csSup hfin ⟨W, rfl, hW⟩
  obtain ⟨W, hW, T, alg, hpac, hT⟩ := hC_ub (kJuntaClass n k) hC inState hin hε0 hε1 hδ0 hδ1
  refine ⟨W, hW, T, alg, hpac, ?_⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hnR : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hkR hnR
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlognk_nn : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
    Real.log_nonneg (by rw [one_le_div hkR]; exact hnR)
  have hlogb_le : Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
      2 * (1 + Real.log ((n : ℝ) / (k : ℝ))) := by
    rw [Real.logb, show Real.exp 1 * (n : ℝ) / (k : ℝ) = Real.exp 1 * ((n : ℝ) / (k : ℝ)) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos hkR).ne', Real.log_exp,
      div_le_iff₀ hlog2_pos]
    nlinarith
  have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast hnat
  have hvc_clean : (Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) : ℝ) ≤
      2 * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + 2 * (2 : ℝ) ^ k) := by
    have h1 : (k : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
        (k : ℝ) * (2 * (1 + Real.log ((n : ℝ) / (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hlogb_le hkR.le
    linarith
  have hlogD_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hlogE_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hsum_le : (Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) : ℝ) +
        Real.log (1 / δ) ≤
      4 * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k + Real.log (1 / δ)) := by
    have hmul_nn : 0 ≤ (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
    linarith
  have hscale_nn : 0 ≤ (C_ub / Real.sqrt ε) * (Real.log (1 / ε)) ^ 9 := by positivity
  calc (T : ℝ)
      ≤ (C_ub / Real.sqrt ε) *
          ((Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) : ℝ) + Real.log (1 / δ)) *
          (Real.log (1 / ε)) ^ 9 := hT
    _ = ((C_ub / Real.sqrt ε) * (Real.log (1 / ε)) ^ 9) *
          ((Cslib.MachineLearning.PACLearning.vcDim (kJuntaClass n k) : ℝ) +
            Real.log (1 / δ)) := by ring
    _ ≤ ((C_ub / Real.sqrt ε) * (Real.log (1 / ε)) ^ 9) *
          (4 * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k + Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left hsum_le hscale_nn
    _ = ((4 * C_ub) / Real.sqrt ε) *
          ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + (2 : ℝ) ^ k + Real.log (1 / δ)) *
          (Real.log (1 / ε)) ^ 9 := by ring

end KJuntaSection

end Papers.arxiv_2309_10887
