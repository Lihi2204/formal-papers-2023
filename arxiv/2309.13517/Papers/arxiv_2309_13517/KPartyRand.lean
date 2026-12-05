module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2309_13517.Defs
public import Papers.arxiv_2309_13517.KPartyRandDist
public import Papers.arxiv_2309_13517.MultiPartyHellinger
public import Papers.arxiv_2309_13517.Preliminary
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized lower bound for multi-party unique-disjointness

This module formalizes the second half of Section 4 (`randomize.tex:215-322`) and Theorem 1.2
(`thm: kdisk_rcc`, `introduction.tex:50-52`) of `arXiv:2309.13517`:

- Product decomposition of the hard distribution under `(Q_{I \ {i}}, W_{I^c})`, proving Lemma
  `and_ic` (`and_ic_lemma`) and Lemma `Projection_lemma` (`projection_lemma_rand`) unconditionally
  from `sq_hellingerSq_div_eighty_le_sum_jensenShannon`.
- Theorem `ic_cost` (`ic_cost_lower_bound`: `I(Q, W : R_C) ≥ n / (400 * k)` for `ε < 0.0001`) and
  Theorem `thm: kdisk_rcc` (`kUDISJ_rand_ecomplexity_lower_bound`,
  `kUDISJ_rand_one_third_lower_bound`, and `kUDISJ_rand_const_error_lower_bound`).
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ## Product decomposition, Lemma `and_ic`, and Lemma `Projection_lemma` -/

section ProjectionRand

variable {k n : ℕ} [NeZero k]

private theorem ennreal_card_prod_inv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] :
    (Fintype.card (α × β) : ℝ≥0∞)⁻¹ =
      (Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

/-- Construct player `j`'s length-`n` input from fixed `(x*, ρ) = u`, player `j`'s bit `bj` at
coordinate `i`, and private-coin bits `ac : ↥(Iᶜ) → Bool` on `Iᶜ`. -/
private def partyInput (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (j : Fin k) (bj : Bool)
    (ac : ↥(Iᶜ) → Bool) :
    Fin n → Bool :=
  fun m ↦
    if hm : m = i then bj
    else if hmI : m ∈ I then u.1 j ⟨m, Finset.mem_erase.mpr ⟨hm, hmI⟩⟩
    else decide (u.2 ⟨m, Finset.mem_compl.mpr hmI⟩ = j) && ac ⟨m, Finset.mem_compl.mpr hmI⟩

/-- Player `j`'s private-coin input distribution when player `j` holds bit `bj` at coordinate `i`.
-/
private noncomputable def partyDist (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (j : Fin k) (bj : Bool) :
    PMF (Fin n → Bool) :=
  (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map (partyInput I i u j bj)

omit [NeZero k] in
/-- Merging independent per-player copies of `↥(Iᶜ) → Bool` along `u.2 : ↥(Iᶜ) → Fin k` yields the
exact same distribution as a single uniform `↥(Iᶜ) → Bool`, because each `m ∈ Iᶜ` belongs to a
unique player `u.2 m`. -/
private theorem pi_partyDist_eq_map (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (b : Fin k → Bool) :
    Cslib.Probability.PMF.pi (fun j ↦ partyDist I i u j (b j)) =
      (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac j ↦ partyInput I i u j (b j) ac := by
  classical
  unfold partyDist
  rw [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype]
  let merge : (Fin k → ↥(Iᶜ) → Bool) → (↥(Iᶜ) → Bool) := fun v m ↦ v (u.2 m) m
  have hfac : (fun (v : Fin k → ↥(Iᶜ) → Bool) j ↦ partyInput I i u j (b j) (v j)) =
      (fun (ac : ↥(Iᶜ) → Bool) j ↦ partyInput I i u j (b j) ac) ∘ merge := by
    funext v j m
    simp only [Function.comp_apply, partyInput, merge]
    split_ifs with hm hmI
    · rfl
    · rfl
    · by_cases hj : u.2 ⟨m, Finset.mem_compl.mpr hmI⟩ = j
      · rw [hj]
      · simp [hj]
  rw [hfac, ← PMF.map_comp]
  congr 1
  -- Show `(uniformOfFintype (Fin k → ↥(Iᶜ) → Bool)).map merge = uniformOfFintype (↥(Iᶜ) → Bool)`.
  let e : (Fin k → ↥(Iᶜ) → Bool) ≃
      (↥(Iᶜ) → Bool) × ({p : Fin k × ↥(Iᶜ) // p.1 ≠ u.2 p.2} → Bool) :=
    { toFun := fun v ↦ (merge v, fun p ↦ v p.1.1 p.1.2)
      invFun := fun q j m ↦ if h : j = u.2 m then q.1 m else q.2 ⟨(j, m), h⟩
      left_inv := fun v ↦ by
        funext j m
        by_cases h : j = u.2 m
        · subst h; simp [merge]
        · simp [h]
      right_inv := fun ⟨ac, rest⟩ ↦ by
        refine Prod.ext (funext fun m ↦ by simp [merge])
          (funext fun ⟨⟨j, m⟩, hj⟩ ↦ by simp [hj]) }
  have hmerge : merge = Prod.fst ∘ e := rfl
  rw [hmerge, ← PMF.map_comp]
  have he_unif : (PMF.uniformOfFintype (Fin k → ↥(Iᶜ) → Bool)).map e =
      PMF.uniformOfFintype ((↥(Iᶜ) → Bool) × ({p : Fin k × ↥(Iᶜ) // p.1 ≠ u.2 p.2} → Bool)) := by
    ext q
    have h := PMF.map_apply_of_injective (PMF.uniformOfFintype (Fin k → ↥(Iᶜ) → Bool))
      e.injective (e.symm q)
    rw [e.apply_symm_apply] at h
    rw [h, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  rw [he_unif]
  ext ac
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [PMF.uniformOfFintype_apply]
  rw [ennreal_card_prod_inv]
  have hinner (a : ↥(Iᶜ) → Bool) :
      (∑ _b : {p : Fin k × ↥(Iᶜ) // p.1 ≠ u.2 p.2} → Bool,
          if ac = a then
            (Fintype.card ({p : Fin k × ↥(Iᶜ) // p.1 ≠ u.2 p.2} → Bool) : ℝ≥0∞)⁻¹ *
              (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹
          else 0) =
        if ac = a then (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : ac = a
    · subst h
      simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
    · simp [h]
  simp_rw [hinner]
  simp

/-- Partition equivalence of `((Fin n → Fin k) × (Fin n → Bool))` along `i ∈ I`, `I.erase i`,
and `Iᶜ`. -/
private def splitWA (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    ((Fin n → Fin k) × (Fin n → Bool)) ≃
      ((↥(I.erase i) → Fin k) × (↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
        (Fin k × Bool × (↥(Iᶜ) → Bool)) where
  toFun p :=
    ((fun m ↦ p.1 m.1, fun m ↦ p.2 m.1, fun m ↦ p.1 m.1),
     (p.1 i, p.2 i, fun m ↦ p.2 m.1))
  invFun q :=
    (fun m ↦
      if h : m = i then q.2.1
      else if hI : m ∈ I then q.1.1 ⟨m, Finset.mem_erase.mpr ⟨h, hI⟩⟩
      else q.1.2.2 ⟨m, Finset.mem_compl.mpr hI⟩,
     fun m ↦
      if h : m = i then q.2.2.1
      else if hI : m ∈ I then q.1.2.1 ⟨m, Finset.mem_erase.mpr ⟨h, hI⟩⟩
      else q.2.2.2 ⟨m, Finset.mem_compl.mpr hI⟩)
  left_inv p := by
    refine Prod.ext (funext fun m ↦ ?_) (funext fun m ↦ ?_)
    · by_cases h : m = i
      · subst h; simp
      · by_cases hI : m ∈ I <;> simp [h, hI]
    · by_cases h : m = i
      · subst h; simp
      · by_cases hI : m ∈ I <;> simp [h, hI]
  right_inv := by
    rintro ⟨⟨wm, am, ρ⟩, ⟨wi, ai, ac⟩⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext ⟨m, hm⟩
      obtain ⟨hmi, hmI⟩ := Finset.mem_erase.mp hm
      simp [hmi, hmI]
    · funext ⟨m, hm⟩
      obtain ⟨hmi, hmI⟩ := Finset.mem_erase.mp hm
      simp [hmi, hmI]
    · funext ⟨m, hm⟩
      have hmI : m ∉ I := Finset.mem_compl.mp hm
      have hmi : m ≠ i := fun h ↦ hmI (h ▸ hi)
      simp [hmi, hmI]
    · simp
    · simp
    · funext ⟨m, hm⟩
      have hmI : m ∉ I := Finset.mem_compl.mp hm
      have hmi : m ≠ i := fun h ↦ hmI (h ▸ hi)
      simp [hmi, hmI]

/-- Under `splitWA`, `waDist` factors into independent uniform left (`I \ {i}`, `Iᶜ`) and right
(`w_i, a_i, a_{Iᶜ}`) components. -/
private theorem waDist_map_splitWA (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    (waDist k n).map (splitWA I i hi) =
      (PMF.uniformOfFintype ((↥(I.erase i) → Fin k) × (↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k))).bind
        fun q₁ ↦ (PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map (q₁, ·) := by
  ext ⟨q₁, q₂⟩
  have h1 : ((waDist k n).map (splitWA I i hi)) (q₁, q₂) =
      waDist k n ((splitWA I i hi).symm (q₁, q₂)) := by
    have := PMF.map_apply_of_injective (waDist k n) (splitWA I i hi).injective
      ((splitWA I i hi).symm (q₁, q₂))
    rwa [Equiv.apply_symm_apply] at this
  rw [h1, bind_map_prodMk_apply, waDist_eq, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply, Fintype.card_congr (splitWA I i hi), ennreal_card_prod_inv,
    mul_comm]

/-- Product factorization of `(obsPair I i, w i, a i, a_{Iᶜ})` under `waDist`: `(obsPair I i)`
has law `obsDistQ`, and independently `(w i, a i, a_{Iᶜ})` is uniform. -/
private theorem obs_indep_rest (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    ((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) =
      (obsDistQ k n I i).bind fun u ↦
        (PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map (u, ·) := by
  let g₁ : ((↥(I.erase i) → Fin k) × (↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) →
      ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :=
    fun q ↦ (fun j m ↦ decide (q.1 m = j) && q.2.1 m, q.2.2)
  have h1 : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
        (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) =
      (fun q ↦ (g₁ q.1, q.2)) ∘ splitWA I i hi := by
    funext ⟨w, a⟩
    refine Prod.ext ?_ rfl
    rw [obsPair_eq]
    refine Prod.ext (funext fun j ↦ funext fun m ↦ ?_) (funext fun m ↦ ?_) <;>
      simp [g₁, splitWA, projX_apply, projW_apply, mkNoInput_apply]
  have hobs : obsDistQ k n I i =
      (PMF.uniformOfFintype ((↥(I.erase i) → Fin k) × (↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k))).map
        g₁ := by
    rw [obsDistQ_eq]
    have h2 : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦ obsPair I i p.1 p.2) =
        (g₁ ∘ Prod.fst) ∘ splitWA I i hi := by
      funext ⟨w, a⟩
      rw [obsPair_eq]
      refine Prod.ext (funext fun j ↦ funext fun m ↦ ?_) (funext fun m ↦ ?_) <;>
        simp [g₁, splitWA, projX_apply, projW_apply, mkNoInput_apply]
    rw [h2, ← PMF.map_comp, waDist_map_splitWA I i hi, ← PMF.map_comp, map_fst_bind_pair]
  rw [h1, ← PMF.map_comp, waDist_map_splitWA I i hi, hobs, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun q₁ ↦ ?_)
  rw [PMF.map_comp]
  rfl

/-- Leaf distribution `μ₀ u` when all players have `false` at coordinate `i`. -/
private noncomputable def leafMu0 (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    PMF (Fin C.leafCount) :=
  C.leafDist (fun j ↦ partyDist I i u j false)

/-- Leaf distribution `μ₁ u` when all players have `true` at coordinate `i` (`yes` at `i`). -/
private noncomputable def leafMu1 (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    PMF (Fin C.leafCount) :=
  C.leafDist (fun j ↦ partyDist I i u j true)

/-- Leaf distribution `μ_j u` when only player `j` has `true` at coordinate `i`. -/
private noncomputable def leafMuAt (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k))
    (j : Fin k) :
    PMF (Fin C.leafCount) :=
  C.leafDist (Function.update (fun r ↦ partyDist I i u r false) j (partyDist I i u j true))

omit [NeZero k] in
private theorem leafMu0_eq_map (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    leafMu0 C I i u =
      (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦
        C.leaf (fun j ↦ partyInput I i u j false ac) := by
  rw [leafMu0, NIHProtocol.leafDist_eq, pi_partyDist_eq_map, PMF.map_comp]
  rfl

omit [NeZero k] in
private theorem leafMu1_eq_map (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    leafMu1 C I i u =
      (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦
        C.leaf (fun j ↦ partyInput I i u j true ac) := by
  rw [leafMu1, NIHProtocol.leafDist_eq, pi_partyDist_eq_map, PMF.map_comp]
  rfl

omit [NeZero k] in
private theorem leafMuAt_eq_map (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k))
    (j : Fin k) :
    leafMuAt C I i u j =
      (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦
        C.leaf (fun r ↦ partyInput I i u r (decide (j = r)) ac) := by
  rw [leafMuAt, NIHProtocol.leafDist_eq]
  have hupd : Function.update (fun r ↦ partyDist I i u r false) j (partyDist I i u j true) =
      fun r ↦ partyDist I i u r (decide (j = r)) := by
    funext r
    by_cases h : r = j
    · subst h; simp
    · simp [Function.update_of_ne h, Ne.symm h]
  rw [hupd, pi_partyDist_eq_map, PMF.map_comp]
  rfl

/-- Conditional `Q`-leaf distribution given `(obs = u)`: average of `μ₀` (weight `1/2`) and
`μ_j` (weight `1/(2k)` each). -/
private noncomputable def leafMuQ (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    PMF (Fin C.leafCount) :=
  (PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map fun r ↦
    C.leaf (fun j ↦ partyInput I i u j (decide (r.1 = j) && r.2.1) r.2.2)

private theorem qMass_eq_obs_mul (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) :
    qMass C I i u R = (obsDistQ k n I i u).toReal * (leafMuQ C I i u R).toReal := by
  rw [qMass_eq]
  have hfac : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
        (obsPair I i p.1 p.2, C.leaf (mkNoInput p.1 p.2))) =
      (fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
          (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦
        (q.1, C.leaf (fun j ↦ partyInput I i q.1 j (decide (q.2.1 = j) && q.2.2.1) q.2.2.2))) ∘
      (fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) := by
    funext ⟨w, a⟩
    refine Prod.ext rfl (congrArg C.leaf (funext fun j ↦ funext fun m ↦ ?_))
    simp only [partyInput, obsPair_eq, projX_apply, projW_apply, mkNoInput_apply]
    by_cases hm : m = i
    · subst hm; simp
    · by_cases hmI : m ∈ I <;> simp [hm, hmI]
  rw [hfac, ← PMF.map_comp, obs_indep_rest I i hi, PMF.map_bind]
  have hbind : ((obsDistQ k n I i).bind fun u' ↦
      ((PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map (u', ·)).map
        fun q ↦ (q.1, C.leaf (fun j ↦
          partyInput I i q.1 j (decide (q.2.1 = j) && q.2.2.1) q.2.2.2))) =
      (obsDistQ k n I i).bind fun u' ↦ (leafMuQ C I i u').map (u', ·) := by
    refine congrArg (PMF.bind _) (funext fun u' ↦ ?_)
    unfold leafMuQ
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hbind, bind_map_prodMk_apply, ENNReal.toReal_mul]

private theorem pMass_eq_obs_mul (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) :
    pMass C I i u R = (obsDistQ k n I i u).toReal * (leafMu1 C I i u R).toReal := by
  rw [pMass_eq]
  have hfac : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
        (obsPair I i p.1 p.2, C.leaf (mkYesInput p.1 p.2 i))) =
      (fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
          (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦
        (q.1, C.leaf (fun j ↦ partyInput I i q.1 j true q.2.2.2))) ∘
      (fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) := by
    funext ⟨w, a⟩
    refine Prod.ext rfl (congrArg C.leaf (funext fun j ↦ funext fun m ↦ ?_))
    simp only [partyInput, obsPair_eq, projX_apply, projW_apply, mkYesInput_apply, mkNoInput_apply]
    by_cases hm : m = i
    · subst hm; simp
    · by_cases hmI : m ∈ I <;> simp [hm, hmI]
  rw [hfac, ← PMF.map_comp, obs_indep_rest I i hi, PMF.map_bind]
  have hproj (u' : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
      ((PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map fun q ↦
          C.leaf (fun j ↦ partyInput I i u' j true q.2.2)) = leafMu1 C I i u' := by
    rw [leafMu1_eq_map]
    have hcomp : (fun q : Fin k × Bool × (↥(Iᶜ) → Bool) ↦
          C.leaf (fun j ↦ partyInput I i u' j true q.2.2)) =
        (fun ac ↦ C.leaf (fun j ↦ partyInput I i u' j true ac)) ∘ (fun q ↦ q.2.2) := rfl
    rw [hcomp, ← PMF.map_comp]
    congr 1
    ext ac
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
    rw [ennreal_card_prod_inv, ennreal_card_prod_inv]
    simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_ofNat, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have h2_ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    calc (k : ℝ≥0∞) * (2 * ((Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ * 2⁻¹ * (k : ℝ≥0∞)⁻¹))
        = (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ *
            ((2 : ℝ≥0∞) * 2⁻¹) * ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) := by
          ring
      _ = (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel h2_ne (by simp),
            ENNReal.mul_inv_cancel hk_ne (ENNReal.natCast_ne_top k), mul_one, mul_one]
  have hbind : ((obsDistQ k n I i).bind fun u' ↦
      ((PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool))).map (u', ·)).map
        fun q ↦ (q.1, C.leaf (fun j ↦ partyInput I i q.1 j true q.2.2.2))) =
      (obsDistQ k n I i).bind fun u' ↦ (leafMu1 C I i u').map (u', ·) := by
    refine congrArg (PMF.bind _) (funext fun u' ↦ ?_)
    rw [← hproj u', PMF.map_comp, PMF.map_comp]
    rfl
  rw [hbind, bind_map_prodMk_apply, ENNReal.toReal_mul]

/-- Lower bound `leafMuQ u R ≥ (1 / 2) * leafMu0 u R`. -/
private theorem half_leafMu0_le_leafMuQ (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k))
    (R : Fin C.leafCount) :
    (leafMu0 C I i u R).toReal / 2 ≤ (leafMuQ C I i u R).toReal := by
  classical
  rw [leafMu0_eq_map, leafMuQ]
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hne1 : ((Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hne2 : ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> first | exact hne1 | exact ENNReal.zero_ne_top),
      ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> first | exact hne2 | exact ENNReal.zero_ne_top)]
  have h1 : ∀ x : Fin k × Bool × (↥(Iᶜ) → Bool),
      (if R = C.leaf (fun r ↦ partyInput I i u r (decide (x.1 = r) && x.2.1) x.2.2)
      then (Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹ else 0).toReal =
      if R = C.leaf (fun r ↦ partyInput I i u r (decide (x.1 = r) && x.2.1) x.2.2)
      then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0 := by
    intro x; split_ifs <;> simp
  have h2 : ∀ ac : ↥(Iᶜ) → Bool,
      (if R = C.leaf (fun r ↦ partyInput I i u r false ac)
      then (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ else 0).toReal =
      if R = C.leaf (fun r ↦ partyInput I i u r false ac)
      then ((Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹).toReal else 0 := by
    intro ac; split_ifs <;> simp
  simp_rw [h1, h2]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hcard : (Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ) =
      (k : ℝ) * 2 * (Fintype.card (↥(Iᶜ) → Bool) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have hfalse_part :
      (∑ _j : Fin k, ∑ ac : ↥(Iᶜ) → Bool,
          (if R = C.leaf (fun r ↦ partyInput I i u r (decide (_j = r) && false) ac)
          then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0)) =
        (∑ ac : ↥(Iᶜ) → Bool,
          if R = C.leaf (fun r ↦ partyInput I i u r false ac)
          then ((Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹).toReal else 0) / 2 := by
    simp only [Bool.and_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ac _ ↦ ?_
    split_ifs
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have hcard_ne : (Fintype.card (↥(Iᶜ) → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hk_ne, hcard_ne]
    · simp
  have hadd : (∑ j : Fin k,
        ((∑ ac : ↥(Iᶜ) → Bool,
            if R = C.leaf (fun r ↦ partyInput I i u r (decide (j = r) && true) ac)
            then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0) +
         (∑ ac : ↥(Iᶜ) → Bool,
            if R = C.leaf (fun r ↦ partyInput I i u r (decide (j = r) && false) ac)
            then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0))) =
      (∑ j : Fin k, ∑ ac : ↥(Iᶜ) → Bool,
          if R = C.leaf (fun r ↦ partyInput I i u r (decide (j = r) && true) ac)
          then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0) +
      (∑ j : Fin k, ∑ ac : ↥(Iᶜ) → Bool,
          if R = C.leaf (fun r ↦ partyInput I i u r (decide (j = r) && false) ac)
          then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0) :=
    Finset.sum_add_distrib
  rw [hadd, hfalse_part]
  have hnn : 0 ≤ ∑ j : Fin k, ∑ ac : ↥(Iᶜ) → Bool,
      if R = C.leaf (fun r ↦ partyInput I i u r (decide (j = r) && true) ac)
      then ((Fintype.card (Fin k × Bool × (↥(Iᶜ) → Bool)) : ℝ≥0∞)⁻¹).toReal else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  linarith

/-- Pointwise Bhattacharyya–bias bound:
`BC(μ₀ u, μ₁ u)^2 ≤ 4 * ∑_R q_u(R) * μ₁_u(R) / (μ₁_u(R) + q_u(R))`. -/
private theorem sq_bhattacharyya_le_four_mul_bias
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :
    bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 ≤
      4 * ∑ R : Fin C.leafCount,
        (leafMuQ C I i u R).toReal *
          ((leafMu1 C I i u R).toReal /
            ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) := by
  rw [bhattacharyya_eq_sum]
  have hstep :
      (∑ R : Fin C.leafCount, Real.sqrt ((leafMu0 C I i u R).toReal * (leafMu1 C I i u R).toReal)) ≤
        Real.sqrt 2 * ∑ R : Fin C.leafCount,
          Real.sqrt ((leafMuQ C I i u R).toReal * (leafMu1 C I i u R).toReal /
              ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) *
            Real.sqrt ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R _ ↦ ?_
    set a := (leafMu0 C I i u R).toReal
    set q := (leafMuQ C I i u R).toReal
    set p := (leafMu1 C I i u R).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hp : 0 ≤ p := ENNReal.toReal_nonneg
    have hle : a ≤ 2 * q := by linarith [half_leafMu0_le_leafMuQ C I i u R]
    rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
    · have hq0 : q = 0 := by linarith
      have ha0 : a = 0 := by linarith
      rw [ha0, zero_mul, Real.sqrt_zero]
      positivity
    · rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hpos.ne',
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin C.leafCount))
    (fun R ↦ Real.sqrt ((leafMuQ C I i u R).toReal * (leafMu1 C I i u R).toReal /
        ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)))
    (fun R ↦ Real.sqrt ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal))
  have hsum1 :
      (∑ R : Fin C.leafCount,
          (Real.sqrt ((leafMuQ C I i u R).toReal * (leafMu1 C I i u R).toReal /
            ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal))) ^ 2) =
        ∑ R : Fin C.leafCount,
          (leafMuQ C I i u R).toReal *
            ((leafMu1 C I i u R).toReal /
              ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) := by
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Real.sq_sqrt (by positivity), mul_div_assoc]
  have hsum2 :
      (∑ R : Fin C.leafCount,
          (Real.sqrt ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) ^ 2) = 2 := by
    have h1 : ∀ R : Fin C.leafCount,
        (Real.sqrt ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) ^ 2 =
          (leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal := fun R ↦
      Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp_rw [h1]
    rw [Finset.sum_add_distrib, sum_toReal, sum_toReal]
    norm_num
  rw [hsum1, hsum2] at hcs
  have hsq : (∑ R : Fin C.leafCount,
      Real.sqrt ((leafMu0 C I i u R).toReal * (leafMu1 C I i u R).toReal)) ^ 2 ≤
      2 * (∑ R : Fin C.leafCount,
        Real.sqrt ((leafMuQ C I i u R).toReal * (leafMu1 C I i u R).toReal /
          ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) *
        Real.sqrt ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal)) ^ 2 := by
    have hnn : 0 ≤ ∑ R : Fin C.leafCount,
        Real.sqrt ((leafMu0 C I i u R).toReal * (leafMu1 C I i u R).toReal) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hsq1 := pow_le_pow_left₀ hnn hstep 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
    exact hsq1
  linarith

private theorem uniform_triple_bind (I : Finset (Fin n)) :
    PMF.uniformOfFintype (Fin k × Bool × (↥(Iᶜ) → Bool)) =
      (PMF.uniformOfFintype (Fin k)).bind fun j ↦
        (PMF.uniformOfFintype Bool).bind fun b ↦
          (PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦ (j, b, ac) := by
  ext ⟨j, b, ac⟩
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [ennreal_card_prod_inv, ennreal_card_prod_inv]
  rw [Fintype.sum_eq_single j (fun j' hj' ↦ by
    have h0 : ∀ b' : Bool, ∑ ac' : ↥(Iᶜ) → Bool,
        (if (j, b, ac) = (j', b', ac') then (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ else 0) = 0 :=
      fun b' ↦ Finset.sum_eq_zero fun ac' _ ↦ by simp [Prod.mk.injEq, Ne.symm hj']
    simp only [h0, mul_zero, Finset.sum_const_zero])]
  rw [Fintype.sum_eq_single b (fun b' hb' ↦ by
    have h0 : ∑ ac' : ↥(Iᶜ) → Bool,
        (if (j, b, ac) = (j, b', ac') then (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun ac' _ ↦ by simp [Prod.mk.injEq, Ne.symm hb']
    simp only [h0, mul_zero])]
  have h0 : ∑ ac' : ↥(Iᶜ) → Bool,
      (if (j, b, ac) = (j, b, ac') then (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ else 0) =
        (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ := by simp
  rw [h0]
  ring

/-- Express `I(A_i; R_C | obsPair I i, W_i)` as the average Jensen–Shannon divergence
`E_{u ~ obsDistQ}[(1 / k) * ∑_j JS(μ₀ u, μ_j u)]`. -/
private theorem condMutualInfo_ai_eq_avg_jensenShannon
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I) :
    condMutualInfo ((waDist k n).map fun p ↦
        ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) =
      ∑ u, (obsDistQ k n I i u).toReal *
        ((∑ j : Fin k, jensenShannon (leafMu0 C I i u) (leafMuAt C I i u j)) / (k : ℝ)) := by
  let kernel (uj : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) (b : Bool) :
      PMF (Fin C.leafCount) :=
    if b then leafMuAt C I i uj.1 uj.2 else leafMu0 C I i uj.1
  let base : PMF (((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) :=
    (obsDistQ k n I i).bind fun u ↦ (PMF.uniformOfFintype (Fin k)).map (u, ·)
  have hlaw :
      ((waDist k n).map fun p ↦
          ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) =
        base.bind fun uj ↦
          (PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map fun R ↦ (uj, b, R) := by
    have hfac : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
          ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) =
        (fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
            (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦
          ((q.1, q.2.1), q.2.2.1,
            C.leaf (fun j ↦ partyInput I i q.1 j (decide (q.2.1 = j) && q.2.2.1) q.2.2.2))) ∘
        (fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) := by
      funext ⟨w, a⟩
      refine Prod.ext rfl (Prod.ext rfl (congrArg C.leaf (funext fun j ↦ funext fun m ↦ ?_)))
      simp only [partyInput, obsPair_eq, projX_apply, projW_apply, mkNoInput_apply]
      by_cases hm : m = i
      · subst hm; simp
      · by_cases hmI : m ∈ I <;> simp [hm, hmI]
    rw [hfac, ← PMF.map_comp, obs_indep_rest I i hi, PMF.map_bind]
    dsimp only [base]
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
    rw [PMF.bind_map, PMF.map_comp, uniform_triple_bind (k := k) I, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun j ↦ ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    rw [PMF.map_comp]
    cases b
    · simp only [kernel, Bool.false_eq_true, ite_false, leafMu0_eq_map, PMF.map_comp]
      congr 1; funext ac; simp [Bool.and_false]
    · simp only [kernel, ite_true, leafMuAt_eq_map, PMF.map_comp]
      congr 1; funext ac; simp [Bool.and_true]
  -- Now evaluate `condMutualInfo` on this exact bind form!
  rw [hlaw]
  -- For fixed `uj`, `I(b; R | uj) = H(R | uj) - H(R | b, uj) = jensenShannon μ₀ μ_j`.
  have hcond_ent : ∀ (μ₀ μ₁ : PMF (Fin C.leafCount)),
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ if b then μ₁ else μ₀) -
        (entropy μ₀ + entropy μ₁) / 2 = jensenShannon μ₀ μ₁ := by
    intro μ₀ μ₁
    rw [jensenShannon_eq_entropy_sub]
    refine congrArg (fun x ↦ entropy x - _) (congrArg (PMF.bind _) (funext fun b ↦ ?_))
    cases b <;> rfl
  -- Compute the four entropies via `entropy_bind_pair`.
  set joint := base.bind fun uj ↦
    (PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map fun R ↦ (uj, b, R)
  have hI : condMutualInfo joint =
      entropy (joint.map fun x ↦ (x.1, x.2.1)) + entropy (joint.map fun x ↦ (x.1, x.2.2)) -
        entropy (joint.map Prod.fst) - entropy joint := by
    have h := condMutualInfo_map joint Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2)
    have hid : (joint.map fun ω ↦ (ω.1, ω.2.1, ω.2.2)) = joint := PMF.map_id joint
    rw [hid] at h
    linarith
  rw [hI]
  have hm_fst : joint.map Prod.fst = base := by
    dsimp [joint]
    rw [PMF.map_bind]
    have h1 : ∀ uj, (((PMF.uniformOfFintype Bool).bind fun b ↦
        (kernel uj b).map fun R ↦ (uj, b, R)).map Prod.fst) = PMF.pure uj := by
      intro uj
      rw [PMF.map_bind]
      have h2 : ∀ b, (((kernel uj b).map fun R ↦ (uj, b, R)).map Prod.fst) = PMF.pure uj := by
        intro b
        rw [PMF.map_comp]
        exact PMF.map_const (kernel uj b) uj
      simp_rw [h2]; exact PMF.bind_const _ _
    simp_rw [h1]; exact PMF.bind_pure _
  have hm_ub : joint.map (fun x ↦ (x.1, x.2.1)) =
      base.bind fun uj ↦ (PMF.uniformOfFintype Bool).map (uj, ·) := by
    dsimp [joint]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun uj ↦ ?_)
    rw [PMF.map_bind]
    have h2 : ∀ b, (((kernel uj b).map fun R ↦ (uj, b, R)).map fun x ↦ (x.1, x.2.1)) =
        PMF.pure (uj, b) := by
      intro b
      rw [PMF.map_comp]
      have hc : ((fun x : (((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) ×
          Bool × Fin C.leafCount ↦ (x.1, x.2.1)) ∘ fun R ↦ (uj, b, R)) =
          Function.const _ (uj, b) := rfl
      rw [hc]
      exact PMF.map_const (kernel uj b) (uj, b)
    simp_rw [h2]; rfl
  have hm_uR : joint.map (fun x ↦ (x.1, x.2.2)) =
      base.bind fun uj ↦ ((PMF.uniformOfFintype Bool).bind (kernel uj)).map (uj, ·) := by
    dsimp [joint]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun uj ↦ ?_)
    rw [PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    rw [PMF.map_comp]; rfl
  have hjoint_eq : joint =
      base.bind fun uj ↦
        ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·)).map (uj, ·) := by
    dsimp [joint]
    refine congrArg (PMF.bind _) (funext fun uj ↦ ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    rw [PMF.map_comp]; rfl
  have hE_ub : entropy (joint.map fun x ↦ (x.1, x.2.1)) =
      entropy base + ∑ uj, (base uj).toReal * entropy (PMF.uniformOfFintype Bool) := by
    rw [hm_ub, entropy_bind_pair]
  have hE_uR : entropy (joint.map fun x ↦ (x.1, x.2.2)) =
      entropy base + ∑ uj, (base uj).toReal *
        entropy ((PMF.uniformOfFintype Bool).bind (kernel uj)) := by
    rw [hm_uR, entropy_bind_pair]
  have hE_joint : entropy joint =
      entropy base + ∑ uj, (base uj).toReal *
        entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·)) := by
    conv_lhs => rw [hjoint_eq]
    exact entropy_bind_pair base _
  rw [hm_fst, hE_ub, hE_uR, hE_joint]
  have hsum_combine :
      (entropy base + ∑ uj, (base uj).toReal * entropy (PMF.uniformOfFintype Bool)) +
        (entropy base + ∑ uj, (base uj).toReal *
          entropy ((PMF.uniformOfFintype Bool).bind (kernel uj))) -
        entropy base -
        (entropy base + ∑ uj, (base uj).toReal *
          entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·))) =
      ∑ uj, (base uj).toReal * jensenShannon (leafMu0 C I i uj.1) (leafMuAt C I i uj.1 uj.2) := by
    have hinner (uj : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) :
        entropy (PMF.uniformOfFintype Bool) +
          entropy ((PMF.uniformOfFintype Bool).bind (kernel uj)) -
          entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·)) =
        jensenShannon (leafMu0 C I i uj.1) (leafMuAt C I i uj.1 uj.2) := by
      rw [entropy_bind_pair, Fintype.sum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, kernel, ite_true, Bool.false_eq_true, ite_false]
      have hJS := hcond_ent (leafMu0 C I i uj.1) (leafMuAt C I i uj.1 uj.2)
      linarith
    have hcomb :
        (∑ uj, (base uj).toReal * entropy (PMF.uniformOfFintype Bool)) +
          (∑ uj, (base uj).toReal * entropy ((PMF.uniformOfFintype Bool).bind (kernel uj))) -
          (∑ uj, (base uj).toReal *
            entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·))) =
        ∑ uj, (base uj).toReal *
          (entropy (PMF.uniformOfFintype Bool) +
            entropy ((PMF.uniformOfFintype Bool).bind (kernel uj)) -
            entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ (kernel uj b).map (b, ·))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner] at hcomb
    linarith
  rw [hsum_combine, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hbase_app (j : Fin k) : (base (u, j)).toReal = (obsDistQ k n I i u).toReal / (k : ℝ) := by
    change (((obsDistQ k n I i).bind fun u' ↦
      (PMF.uniformOfFintype (Fin k)).map (u', ·)) (u, j)).toReal = _
    rw [bind_map_prodMk_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [hbase_app, div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]

/-- **Lemma `and_ic` (`randomize.tex:274-281`)**, proved unconditionally under standard Lean axioms:
if `overallBias C I i ≤ δ` with `δ < 0.02` (`i ∈ I`), then
`I(A_i; R_C | Q_{I \ {i}}, W) ≥ (1 - 2 √δ)^2 / (80 * k) ≥ 1 / (200 * k)`. -/
theorem and_ic_lemma (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) {δ : ℝ} (hδ : δ < 2 / 100)
    (hbias : overallBias C I i ≤ δ) :
    1 / (200 * (k : ℝ)) ≤
      condMutualInfo ((waDist k n).map fun p ↦
        ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) := by
  rw [condMutualInfo_ai_eq_avg_jensenShannon C I i hi]
  -- Step 1: lower bound `∑_j JS(μ₀ u, μ_j u)` by `hellingerSq(μ₀ u, μ₁ u)^2 / 80`.
  have hstep1 :
      (∑ u, (obsDistQ k n I i u).toReal *
          hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) ^ 2) / (80 * (k : ℝ)) ≤
        ∑ u, (obsDistQ k n I i u).toReal *
          ((∑ j : Fin k, jensenShannon (leafMu0 C I i u) (leafMuAt C I i u j)) / (k : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hJS := sq_hellingerSq_div_eighty_le_sum_jensenShannon C
      (fun j ↦ partyDist I i u j false) (fun j ↦ partyDist I i u j true)
    have hJS' : hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 / 80 ≤
        ∑ j : Fin k, jensenShannon (leafMu0 C I i u) (leafMuAt C I i u j) := hJS
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have hdiv : hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 / (80 * (k : ℝ)) ≤
        (∑ j : Fin k, jensenShannon (leafMu0 C I i u) (leafMuAt C I i u j)) / (k : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hJS' hk_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (ENNReal.toReal_nonneg (a := obsDistQ k n I i u))
    simpa [mul_div_assoc] using hmul
  -- Step 2: express `overallBias C I i` as `∑_u obsDistQ u * localBias u`.
  let localBias (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) : ℝ :=
    ∑ R : Fin C.leafCount,
      (leafMuQ C I i u R).toReal *
        ((leafMu1 C I i u R).toReal /
          ((leafMu1 C I i u R).toReal + (leafMuQ C I i u R).toReal))
  have hoverall_eq : overallBias C I i = ∑ u, (obsDistQ k n I i u).toReal * localBias u := by
    rw [overallBias_eq]
    have hterm (R : Fin C.leafCount) :
        (leafDistQ C R).toReal * rectBias C I i R =
          ∑ u, qMass C I i u R * coordBias C I i u R := by
      rw [rectBias_eq]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := leafDistQ C R)) with h0 | hpos
      · rw [← h0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hsum0 : ∑ u', qMass C I i u' R = 0 := by rw [sum_qMass_eq, ← h0]
        have hq0 : qMass C I i u R = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ by
            rw [qMass_eq]; exact ENNReal.toReal_nonneg).mp hsum0 u (Finset.mem_univ u)
        rw [hq0, zero_mul]
      · exact mul_div_cancel₀ _ hpos.ne'
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [coordBias_eq, qMass_eq_obs_mul C I i hi, pMass_eq_obs_mul C I i hi]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := obsDistQ k n I i u)) with hu0 | hupos
    · rw [← hu0]; simp
    · rw [← mul_add, mul_div_mul_left _ _ hupos.ne', mul_assoc]
  -- Step 3: `E[BC(μ₀, μ₁)] ≤ 2 √δ`, hence `E[h²(μ₀, μ₁)] ≥ 1 - 2 √δ > 0.7`.
  have hBC_avg : (∑ u, (obsDistQ k n I i u).toReal *
      bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2 ≤ 4 * δ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)))
      (fun u ↦ Real.sqrt (obsDistQ k n I i u).toReal)
      (fun u ↦ Real.sqrt (obsDistQ k n I i u).toReal *
        bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u))
    have hlhs : (∑ u, Real.sqrt (obsDistQ k n I i u).toReal *
        (Real.sqrt (obsDistQ k n I i u).toReal *
          bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u))) =
        ∑ u, (obsDistQ k n I i u).toReal *
          bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : (∑ u, (Real.sqrt (obsDistQ k n I i u).toReal) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      exact sum_toReal _
    have hrhs2 : (∑ u, (Real.sqrt (obsDistQ k n I i u).toReal *
        bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2) ≤ 4 * δ := by
      calc (∑ u, (Real.sqrt (obsDistQ k n I i u).toReal *
              bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2)
          = ∑ u, (obsDistQ k n I i u).toReal *
              bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ ∑ u, (obsDistQ k n I i u).toReal * (4 * localBias u) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
              (sq_bhattacharyya_le_four_mul_bias C I i u) ENNReal.toReal_nonneg
        _ = 4 * overallBias C I i := by
            rw [hoverall_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ ≤ 4 * δ := by linarith
    rw [hlhs, hrhs1, one_mul] at hcs
    exact hcs.trans hrhs2
  have hBC_le : ∑ u, (obsDistQ k n I i u).toReal *
      bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) ≤ 3 / 10 := by
    have hnn : 0 ≤ ∑ u, (obsDistQ k n I i u).toReal *
        bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (bhattacharyya_nonneg _ _)
    have hlt : (∑ u, (obsDistQ k n I i u).toReal *
        bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      have : 4 * δ ≤ (3 / 10 : ℝ) ^ 2 := by linarith
      exact hBC_avg.trans this
    nlinarith
  -- Step 4: `E[h²] = 1 - E[BC] ≥ 7 / 10`, and `E[(h²)²] ≥ (E[h²])² ≥ 49 / 100`.
  have hH_avg : (7 / 10 : ℝ) ≤ ∑ u, (obsDistQ k n I i u).toReal *
      hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) := by
    have heq : (∑ u, (obsDistQ k n I i u).toReal *
          hellingerSq (leafMu0 C I i u) (leafMu1 C I i u)) =
        1 - ∑ u, (obsDistQ k n I i u).toReal *
          bhattacharyya (leafMu0 C I i u) (leafMu1 C I i u) := by
      simp_rw [hellingerSq_eq_one_sub_bhattacharyya, mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, sum_toReal]
    linarith
  have hH_sq : (49 / 100 : ℝ) ≤ ∑ u, (obsDistQ k n I i u).toReal *
      hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)))
      (fun u ↦ Real.sqrt (obsDistQ k n I i u).toReal)
      (fun u ↦ Real.sqrt (obsDistQ k n I i u).toReal *
        hellingerSq (leafMu0 C I i u) (leafMu1 C I i u))
    have hlhs : (∑ u, Real.sqrt (obsDistQ k n I i u).toReal *
        (Real.sqrt (obsDistQ k n I i u).toReal *
          hellingerSq (leafMu0 C I i u) (leafMu1 C I i u))) =
        ∑ u, (obsDistQ k n I i u).toReal *
          hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : (∑ u, (Real.sqrt (obsDistQ k n I i u).toReal) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      exact sum_toReal _
    have hrhs2 : (∑ u, (Real.sqrt (obsDistQ k n I i u).toReal *
        hellingerSq (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2) =
        ∑ u, (obsDistQ k n I i u).toReal *
          hellingerSq (leafMu0 C I i u) (leafMu1 C I i u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    have hsq : (49 / 100 : ℝ) ≤ (∑ u, (obsDistQ k n I i u).toReal *
        hellingerSq (leafMu0 C I i u) (leafMu1 C I i u)) ^ 2 := by nlinarith
    exact hsq.trans hcs
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hfinal : 1 / (200 * (k : ℝ)) ≤ (49 / 100 : ℝ) / (80 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hfinal.trans ((div_le_div_of_nonneg_right hH_sq (by positivity)).trans hstep1)

/-- Entropy of uniform coordinates under `waDist`: `H(W, A_I) = n log₂ k + |I|` and
`H(W_{Iᶜ}) = |Iᶜ| log₂ k`, hence `H(W, A_I) - H(W_{Iᶜ}) = |I| · (log₂ k + 1)`. -/
private theorem entropy_projX_projW_sub (I : Finset (Fin n)) :
    entropy ((waDist k n).map fun p ↦
        (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1))) -
      entropy ((waDist k n).map fun p ↦ projW Iᶜ p.1) =
    (I.card : ℝ) * (Real.logb 2 (k : ℝ) + 1) := by
  -- Bijection `(projW Iᶜ w, projX I x, projW I w) ↔ (w, a_I)`!
  let eAll : ((Fin n → Fin k) × (I → Bool)) →
      ((↥(Iᶜ) → Fin k) × ((Fin k → I → Bool) × (I → Fin k))) :=
    fun q ↦ (projW Iᶜ q.1, (fun j m ↦ decide (q.1 m.1 = j) && q.2 m, projW I q.1))
  have heAll : Function.Injective eAll := by
    rintro ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ h
    simp only [eAll, Prod.mk.injEq] at h
    have hw : w₁ = w₂ := by
      funext m
      by_cases hm : m ∈ I
      · simpa [projW_apply] using congrFun h.2.2 ⟨m, hm⟩
      · simpa [projW_apply] using congrFun h.1 ⟨m, Finset.mem_compl.mpr hm⟩
    subst hw
    refine Prod.ext rfl (funext fun ⟨m, hm⟩ ↦ ?_)
    have := congrFun (congrFun h.2.1 (w₁ m)) ⟨m, hm⟩
    simpa using this
  have hH1 :
      entropy ((waDist k n).map fun p ↦
          (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1))) =
        entropy ((waDist k n).map fun p ↦ (p.1, fun m : I ↦ p.2 m.1)) :=
    entropy_map_eq_of_comp (waDist k n) heAll fun _ _ ↦ by
      refine Prod.ext rfl (Prod.ext (funext fun j ↦ funext fun m ↦ ?_) rfl)
      simp [eAll, projX_apply, mkNoInput_apply]
  -- Pushforward of `waDist` to `(w, a_I)` is uniform on `(Fin n → Fin k) × (I → Bool)`.
  have hunif1 : ((waDist k n).map fun p ↦ (p.1, fun m : I ↦ p.2 m.1)) =
      PMF.uniformOfFintype ((Fin n → Fin k) × (I → Bool)) := by
    let e : ((Fin n → Fin k) × (Fin n → Bool)) ≃
        ((Fin n → Fin k) × (I → Bool)) × (↥(Iᶜ) → Bool) :=
      { toFun := fun p ↦ ((p.1, fun m ↦ p.2 m.1), fun m ↦ p.2 m.1)
        invFun := fun q ↦ (q.1.1, fun m ↦
          if h : m ∈ I then q.1.2 ⟨m, h⟩ else q.2 ⟨m, Finset.mem_compl.mpr h⟩)
        left_inv := fun ⟨w, a⟩ ↦ Prod.ext rfl (funext fun m ↦ by by_cases h : m ∈ I <;> simp [h])
        right_inv := fun ⟨⟨w, a₁⟩, a₂⟩ ↦ Prod.ext
          (Prod.ext rfl (funext fun ⟨m, hm⟩ ↦ by simp [hm]))
          (funext fun ⟨m, hm⟩ ↦ by simp [Finset.mem_compl.mp hm]) }
    have hcomp : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦ (p.1, fun m : I ↦ p.2 m.1)) =
        Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp]
    have heu : (waDist k n).map e =
        PMF.uniformOfFintype (((Fin n → Fin k) × (I → Bool)) × (↥(Iᶜ) → Bool)) := by
      ext q
      have := PMF.map_apply_of_injective (waDist k n) e.injective (e.symm q)
      rw [Equiv.apply_symm_apply] at this
      rw [this, waDist_eq]
      simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    rw [heu]
    ext q
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [ennreal_card_prod_inv]
    have hinner (a : (Fin n → Fin k) × (I → Bool)) :
        (∑ _b : ↥(Iᶜ) → Bool, if q = a then
            (Fintype.card (↥(Iᶜ) → Bool) : ℝ≥0∞)⁻¹ *
              (Fintype.card ((Fin n → Fin k) × (I → Bool)) : ℝ≥0∞)⁻¹ else 0) =
          if q = a then (Fintype.card ((Fin n → Fin k) × (I → Bool)) : ℝ≥0∞)⁻¹ else 0 := by
      by_cases h : q = a
      · subst h
        simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
      · simp [h]
    simp_rw [hinner]
    simp
  -- Pushforward of `waDist` to `projW Iᶜ` is uniform on `Iᶜ → Fin k`.
  have hunif2 : ((waDist k n).map fun p ↦ projW Iᶜ p.1) = PMF.uniformOfFintype (↥(Iᶜ) → Fin k) := by
    let e : ((Fin n → Fin k) × (Fin n → Bool)) ≃
        (↥(Iᶜ) → Fin k) × ((I → Fin k) × (Fin n → Bool)) :=
      { toFun := fun p ↦ (projW Iᶜ p.1, (projW I p.1, p.2))
        invFun := fun q ↦ (fun m ↦
          if h : m ∈ I then q.2.1 ⟨m, h⟩ else q.1 ⟨m, Finset.mem_compl.mpr h⟩, q.2.2)
        left_inv := fun ⟨w, a⟩ ↦ Prod.ext (funext fun m ↦ by
          by_cases h : m ∈ I <;> simp [projW_apply, h]) rfl
        right_inv := fun ⟨wc, wI, a⟩ ↦ Prod.ext
          (funext fun ⟨m, hm⟩ ↦ by simp [projW_apply, Finset.mem_compl.mp hm])
          (Prod.ext (funext fun ⟨m, hm⟩ ↦ by simp [projW_apply, hm]) rfl) }
    have hcomp : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦ projW Iᶜ p.1) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp]
    have heu : (waDist k n).map e =
        PMF.uniformOfFintype ((↥(Iᶜ) → Fin k) × ((I → Fin k) × (Fin n → Bool))) := by
      ext q
      have := PMF.map_apply_of_injective (waDist k n) e.injective (e.symm q)
      rw [Equiv.apply_symm_apply] at this
      rw [this, waDist_eq]
      simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    rw [heu]
    ext q
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [ennreal_card_prod_inv]
    have hinner (a : ↥(Iᶜ) → Fin k) :
        (∑ _b : (I → Fin k) × (Fin n → Bool), if q = a then
            (Fintype.card ((I → Fin k) × (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
              (Fintype.card (↥(Iᶜ) → Fin k) : ℝ≥0∞)⁻¹ else 0) =
          if q = a then (Fintype.card (↥(Iᶜ) → Fin k) : ℝ≥0∞)⁻¹ else 0 := by
      by_cases h : q = a
      · subst h
        simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
      · simp [h]
    simp_rw [hinner]
    simp
  rw [hH1, hunif1, hunif2, entropy_uniform, entropy_uniform]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  have hcompl : (Iᶜ.card : ℝ) = (n : ℝ) - (I.card : ℝ) := by
    have hnat : Iᶜ.card + I.card = n := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    have : (Iᶜ.card : ℝ) + (I.card : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hcompl]
  ring

/-- **Lemma `Projection_lemma` (`randomize.tex:215-220`)**: for any `I ⊆ Fin n`, `i ∈ I`, and
`δ < 0.02`, if `overallBias C I i ≤ δ`, then projecting out coordinate `i` increases the
average density by at least `1 / (200 * k)`:
`avgDensity C (I.erase i) ≥ avgDensity C I + 1 / (200 * k)`. -/
theorem projection_lemma_rand (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) {δ : ℝ} (hδ : δ < 2 / 100)
    (hbias : overallBias C I i ≤ δ) :
    avgDensity C I + 1 / (200 * (k : ℝ)) ≤ avgDensity C (I.erase i) := by
  have hstep1 := and_ic_lemma C hi hδ hbias
  -- Relate `avgDensity C (I.erase i) - avgDensity C I` to `condMutualInfo` via entropy chain rule.
  rw [avgDensity_eq, avgDensity_eq, condMutualInfo_map, condMutualInfo_map]
  have hU_I := entropy_projX_projW_sub (k := k) I
  have hU_Ie := entropy_projX_projW_sub (k := k) (I.erase i)
  have hcard_Ie : ((I.erase i).card : ℝ) = (I.card : ℝ) - 1 := by
    have hnat : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
    have : ((I.erase i).card : ℝ) + 1 = (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  -- Step A: `H(W_{(I.erase i)ᶜ}, R) - H(W_{Iᶜ}, R) ≤ log₂ k`.
  have hW_step :
      entropy ((waDist k n).map fun p ↦ (projW (I.erase i)ᶜ p.1, C.leaf (mkNoInput p.1 p.2))) -
        entropy ((waDist k n).map fun p ↦ (projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2))) ≤
      Real.logb 2 (k : ℝ) := by
    let eW : (((↥(Iᶜ) → Fin k) × Fin C.leafCount) × Fin k) →
        ((↥((I.erase i)ᶜ) → Fin k) × Fin C.leafCount) :=
      fun q ↦ (fun ⟨m, hm⟩ ↦
        if hmi : m = i then q.2
        else q.1.1 ⟨m, Finset.mem_compl.mpr fun hmI ↦
          (Finset.mem_compl.mp hm) (Finset.mem_erase.mpr ⟨hmi, hmI⟩)⟩, q.1.2)
    have heW : Function.Injective eW := by
      rintro ⟨⟨w₁, r₁⟩, j₁⟩ ⟨⟨w₂, r₂⟩, j₂⟩ h
      simp only [eW, Prod.mk.injEq] at h
      have hj : j₁ = j₂ := by
        have := congrFun h.1 ⟨i, Finset.mem_compl.mpr (Finset.notMem_erase i I)⟩
        simpa using this
      have hw : w₁ = w₂ := by
        funext ⟨m, hm⟩
        have hmI : m ∉ I := Finset.mem_compl.mp hm
        have hmi : m ≠ i := fun heq ↦ hmI (heq ▸ hi)
        have hmem : m ∈ (I.erase i)ᶜ :=
          Finset.mem_compl.mpr fun hm' ↦ hmI (Finset.mem_of_mem_erase hm')
        have := congrFun h.1 ⟨m, hmem⟩
        simpa [hmi] using this
      exact Prod.ext (Prod.ext hw h.2) hj
    have hEq :
        entropy ((waDist k n).map fun p ↦ (projW (I.erase i)ᶜ p.1, C.leaf (mkNoInput p.1 p.2))) =
          entropy ((waDist k n).map fun p ↦
            ((projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2)), p.1 i)) :=
      entropy_map_eq_of_comp (waDist k n) heW fun ⟨w, a⟩ _ ↦ by
        refine Prod.ext (funext fun ⟨m, hm⟩ ↦ ?_) rfl
        by_cases hmi : m = i
        · subst hmi; simp [eW, projW_apply]
        · simp [eW, projW_apply, hmi]
    rw [hEq]
    have hsub := entropy_le_entropy_map_fst_add_entropy_map_snd
      ((waDist k n).map fun p ↦ ((projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2)), p.1 i))
    rw [PMF.map_comp, PMF.map_comp] at hsub
    have hlog : entropy ((waDist k n).map fun p ↦ p.1 i) ≤ Real.logb 2 (k : ℝ) := by
      simpa [Fintype.card_fin] using entropy_le_log_card ((waDist k n).map fun p ↦ p.1 i)
    have hfst : ((waDist k n).map (Prod.fst ∘ fun p ↦
        ((projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2)), p.1 i))) =
        (waDist k n).map fun p ↦ (projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2)) := rfl
    have hsnd : ((waDist k n).map (Prod.snd ∘ fun p ↦
        ((projW Iᶜ p.1, C.leaf (mkNoInput p.1 p.2)), p.1 i))) =
        (waDist k n).map fun p ↦ p.1 i := rfl
    rw [hfst, hsnd] at hsub
    linarith
  -- Step B: `H(W, Q_I, R) - H(W, Q_{I \ {i}}, R) ≤ H(A_i | obsPair, W_i, R)`.
  have hQ_step :
      entropy ((waDist k n).map fun p ↦
          (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1), C.leaf (mkNoInput p.1 p.2))) -
        entropy ((waDist k n).map fun p ↦
          (projW (I.erase i)ᶜ p.1,
            (projX (I.erase i) (mkNoInput p.1 p.2), projW (I.erase i) p.1),
            C.leaf (mkNoInput p.1 p.2))) ≤
      1 - condMutualInfo ((waDist k n).map fun p ↦
        ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) := by
    -- Biject `(W_{Iᶜ}, Q_I, W_I, R)` with `((obs, W_i, R), W_{I \ {i}}, A_i)` and
    -- `(W_{(I \ {i})ᶜ}, Q_{I \ {i}}, W_{I \ {i}}, R)` with `((obs, W_i, R), W_{I \ {i}})`.
    let B (p : (Fin n → Fin k) × (Fin n → Bool)) :=
      ((obsPair I i p.1 p.2, p.1 i), C.leaf (mkNoInput p.1 p.2))
    let eL : (((((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) × Fin C.leafCount) ×
        (↥(I.erase i) → Fin k) × Bool) →
        ((↥(Iᶜ) → Fin k) × ((Fin k → I → Bool) × (I → Fin k)) × Fin C.leafCount) :=
      fun q ↦
        (q.1.1.1.2,
         ((fun j ⟨m, hm⟩ ↦ if hmi : m = i then decide (q.1.1.2 = j) && q.2.2
             else q.1.1.1.1 j ⟨m, Finset.mem_erase.mpr ⟨hmi, hm⟩⟩,
           fun ⟨m, hm⟩ ↦ if hmi : m = i then q.1.1.2
             else q.2.1 ⟨m, Finset.mem_erase.mpr ⟨hmi, hm⟩⟩),
          q.1.2))
    have heL : Function.Injective eL := by
      rintro ⟨⟨⟨⟨x₁, ρ₁⟩, j₁⟩, r₁⟩, wm₁, b₁⟩ ⟨⟨⟨⟨x₂, ρ₂⟩, j₂⟩, r₂⟩, wm₂, b₂⟩ h
      simp only [eL, Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨hx, hw⟩, rfl⟩
      have hj : j₁ = j₂ := by
        have := congrFun hw ⟨i, hi⟩
        simpa using this
      subst hj
      have hwm : wm₁ = wm₂ := by
        funext ⟨m, hm⟩
        obtain ⟨hmi, hmI⟩ := Finset.mem_erase.mp hm
        have := congrFun hw ⟨m, hmI⟩
        simpa [hmi] using this
      subst hwm
      have hb : b₁ = b₂ := by
        have := congrFun (congrFun hx j₁) ⟨i, hi⟩
        simpa using this
      subst hb
      have hx' : x₁ = x₂ := by
        funext j ⟨m, hm⟩
        obtain ⟨hmi, hmI⟩ := Finset.mem_erase.mp hm
        have := congrFun (congrFun hx j) ⟨m, hmI⟩
        simpa [hmi] using this
      subst hx'
      rfl
    let eR : (((((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) × Fin C.leafCount) ×
        (↥(I.erase i) → Fin k)) →
        ((↥((I.erase i)ᶜ) → Fin k) × ((Fin k → ↥(I.erase i) → Bool) × (↥(I.erase i) → Fin k)) ×
          Fin C.leafCount) :=
      fun q ↦
        (fun ⟨m, hm⟩ ↦
          if hmi : m = i then q.1.1.2
          else q.1.1.1.2 ⟨m, Finset.mem_compl.mpr fun hmI ↦
            (Finset.mem_compl.mp hm) (Finset.mem_erase.mpr ⟨hmi, hmI⟩)⟩,
         ((q.1.1.1.1, q.2), q.1.2))
    have heR : Function.Injective eR := by
      rintro ⟨⟨⟨⟨x₁, ρ₁⟩, j₁⟩, r₁⟩, wm₁⟩ ⟨⟨⟨⟨x₂, ρ₂⟩, j₂⟩, r₂⟩, wm₂⟩ h
      simp only [eR, Prod.mk.injEq] at h
      rcases h with ⟨hρ, ⟨rfl, rfl⟩, rfl⟩
      have hj : j₁ = j₂ := by
        have := congrFun hρ ⟨i, Finset.mem_compl.mpr (Finset.notMem_erase i I)⟩
        simpa using this
      subst hj
      have hρ' : ρ₁ = ρ₂ := by
        funext ⟨m, hm⟩
        have hmI : m ∉ I := Finset.mem_compl.mp hm
        have hmi : m ≠ i := fun heq ↦ hmI (heq ▸ hi)
        have hmem : m ∈ (I.erase i)ᶜ :=
          Finset.mem_compl.mpr fun hm' ↦ hmI (Finset.mem_of_mem_erase hm')
        have := congrFun hρ ⟨m, hmem⟩
        simpa [hmi] using this
      subst hρ'
      rfl
    have hHL :
        entropy ((waDist k n).map fun p ↦
            (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1),
              C.leaf (mkNoInput p.1 p.2))) =
          entropy ((waDist k n).map fun p ↦ (B p, projW (I.erase i) p.1, p.2 i)) :=
      entropy_map_eq_of_comp (waDist k n) heL fun ⟨w, a⟩ _ ↦ by
        refine Prod.ext (by simp [eL, B, obsPair_eq])
          (Prod.ext (Prod.ext (funext fun j ↦ funext fun ⟨m, hm⟩ ↦ ?_)
            (funext fun ⟨m, hm⟩ ↦ ?_)) rfl)
        · by_cases hmi : m = i
          · subst hmi; simp [eL, B, mkNoInput_apply, projX_apply]
          · simp [eL, B, obsPair_eq, projX_apply, hmi]
        · by_cases hmi : m = i
          · subst hmi; simp [eL, B, projW_apply]
          · simp [eL, projW_apply, hmi]
    have hHR :
        entropy ((waDist k n).map fun p ↦
            (projW (I.erase i)ᶜ p.1,
              (projX (I.erase i) (mkNoInput p.1 p.2), projW (I.erase i) p.1),
              C.leaf (mkNoInput p.1 p.2))) =
          entropy ((waDist k n).map fun p ↦ (B p, projW (I.erase i) p.1)) :=
      entropy_map_eq_of_comp (waDist k n) heR fun ⟨w, a⟩ _ ↦ by
        refine Prod.ext (funext fun ⟨m, hm⟩ ↦ ?_)
          (Prod.ext (Prod.ext (by simp [eR, B, obsPair_eq]) rfl) rfl)
        by_cases hmi : m = i
        · subst hmi; simp [eR, B, projW_apply]
        · simp [eR, B, obsPair_eq, projW_apply, hmi]
    rw [hHL, hHR]
    -- Apply `condMutualInfo_nonneg` for `I(W_{I \ {i}}; A_i | B)`!
    have hnonneg := condMutualInfo_nonneg
      ((waDist k n).map fun p ↦ (B p, projW (I.erase i) p.1, p.2 i))
    rw [condMutualInfo_map] at hnonneg
    -- `H(B, W_{I \ {i}}, A_i) - H(B, W_{I \ {i}}) ≤ H(B, A_i) - H(B)`.
    rw [condMutualInfo_map]
    -- `H(obs, w_i, a_i) - H(obs, w_i) = 1` as `a_i` is uniform `Bool` independent of `(obs, w_i)`.
    have hai_indep :
        ((waDist k n).map fun p ↦ ((obsPair I i p.1 p.2, p.1 i), p.2 i)) =
          (((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, p.1 i)).bind fun uj ↦
            (PMF.uniformOfFintype Bool).map (uj, ·)) := by
      have hfac1 : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
            ((obsPair I i p.1 p.2, p.1 i), p.2 i)) =
          (fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
              (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦
            ((q.1, q.2.1), q.2.2.1)) ∘
          (fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) := rfl
      have hfac2 : (fun p : (Fin n → Fin k) × (Fin n → Bool) ↦
            (obsPair I i p.1 p.2, p.1 i)) =
          (fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
              (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦
            (q.1, q.2.1)) ∘
          (fun p ↦ (obsPair I i p.1 p.2, p.1 i, p.2 i, fun m : ↥(Iᶜ) ↦ p.2 m.1)) := rfl
      rw [hfac1, hfac2, ← PMF.map_comp, ← PMF.map_comp, obs_indep_rest I i hi,
        PMF.map_bind, PMF.map_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
      rw [PMF.map_comp, PMF.map_comp, uniform_triple_bind (k := k) I,
        PMF.map_bind, PMF.map_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun j ↦ ?_)
      rw [PMF.map_bind, PMF.map_bind, PMF.bind_bind]
      have h1 (b : Bool) :
          (((PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦ (j, b, ac)).map
              ((fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
                  (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦ ((q.1, q.2.1), q.2.2.1)) ∘
                Prod.mk u)) = PMF.pure ((u, j), b) := by
        rw [PMF.map_comp]
        exact PMF.map_const _ ((u, j), b)
      have h2 (b : Bool) :
          (((PMF.uniformOfFintype (↥(Iᶜ) → Bool)).map fun ac ↦ (j, b, ac)).map
              ((fun q : ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) ×
                  (Fin k × Bool × (↥(Iᶜ) → Bool)) ↦ (q.1, q.2.1)) ∘
                Prod.mk u)) = PMF.pure (u, j) := by
        rw [PMF.map_comp]
        exact PMF.map_const _ (u, j)
      simp_rw [h1, h2, PMF.pure_bind]
      rw [PMF.bind_const]
      rfl
    have hH_ai :
        entropy ((waDist k n).map fun p ↦ ((obsPair I i p.1 p.2, p.1 i), p.2 i)) -
          entropy ((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, p.1 i)) = 1 := by
      rw [hai_indep, entropy_prod, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num)]
      ring
    -- Also `H(B, A_i) = H((obs, W_i), A_i, R)`.
    let eSwap :
        ((((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) × Bool × Fin C.leafCount) →
        (((((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) × Fin k) × Fin C.leafCount) × Bool) :=
      fun q ↦ ((q.1, q.2.2), q.2.1)
    have heSwap : Function.Injective eSwap := by
      rintro ⟨a₁, b₁, r₁⟩ ⟨a₂, b₂, r₂⟩ h
      simp only [eSwap, Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
    have hH_swap :
        entropy ((waDist k n).map fun p ↦ (B p, p.2 i)) =
          entropy ((waDist k n).map fun p ↦
            ((obsPair I i p.1 p.2, p.1 i), p.2 i, C.leaf (mkNoInput p.1 p.2))) :=
      entropy_map_eq_of_comp (waDist k n) heSwap fun _ _ ↦ rfl
    linarith
  have hU_diff :
      (I.card : ℝ) * (Real.logb 2 (k : ℝ) + 1) -
        ((I.erase i).card : ℝ) * (Real.logb 2 (k : ℝ) + 1) =
      Real.logb 2 (k : ℝ) + 1 := by
    rw [hcard_Ie]; ring
  linarith [hU_I, hU_Ie, hU_diff, hW_step, hQ_step, hstep1]

end ProjectionRand

/-! ## Theorem 4.3 (`ic_cost`) and Theorem 1.2 (`thm: kdisk_rcc`) -/

section MainRandTheorem

/-- **Theorem 4.3 (`ic_cost`, `randomize.tex:45-54`)**: for `k ≥ 2`, `n ≥ 1`, and `0 ≤ ε < 0.0001`,
any deterministic `k`-party NIH protocol `C` with error at most `ε` under `distP` satisfies
`I(Q, W : R_C) ≥ n / (400 * k)`. -/
theorem ic_cost_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 10000)
    (herr : @NIHProtocol.distributionalError _ _ _ C
        (@distP k n ⟨by omega⟩ ⟨by omega⟩) (fun x b ↦ kUDISJFun k n x = b) ≤ ε) :
    (n : ℝ) / (400 * (k : ℝ)) ≤
      mutualInfo ((@waDist k n ⟨by omega⟩).map fun p ↦
        ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2))) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨J, hJ_card, hJ_bias⟩ := error_bias_and_bias_lemma hk hε0 hε herr
  -- Inductively project out every coordinate `i ∈ J` starting from `Finset.univ`.
  have hiter : ∀ S : Finset (Fin n), S ⊆ J →
      avgDensity C Finset.univ + (S.card : ℝ) / (200 * (k : ℝ)) ≤
        avgDensity C (Finset.univ \ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a S ha ih =>
      intro hsub
      have haJ : a ∈ J := hsub (Finset.mem_insert_self a S)
      have hSsub : S ⊆ J := (Finset.subset_insert a S).trans hsub
      have hih := ih hSsub
      have ha_in : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
      have hbias_a := hJ_bias a haJ (Finset.univ \ S)
      have hproj := projection_lemma_rand C ha_in hbias_a.2 hbias_a.1
      have hsdiff : (Finset.univ \ S).erase a = Finset.univ \ insert a S := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or]
      rw [hsdiff] at hproj
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_div]
      linarith
  have hJ := hiter J Subset.rfl
  have hnonpos := avgDensity_nonpos C (Finset.univ \ J)
  have huniv := neg_avgDensity_univ C
  have hdiv : (n : ℝ) / (400 * (k : ℝ)) ≤ (J.card : ℝ) / (200 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hgoal : (n : ℝ) / (400 * (k : ℝ)) ≤ -avgDensity C Finset.univ := by linarith
  simpa only [huniv] using hgoal

/-- Deterministic distributional depth lower bound under `distP` for `ε < 0.0001`. -/
theorem kUDISJ_dist_depth_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 10000)
    (herr : @NIHProtocol.distributionalError _ _ _ C
        (@distP k n ⟨by omega⟩ ⟨by omega⟩) (fun x b ↦ kUDISJFun k n x = b) ≤ ε) :
    (n : ℝ) / (400 * (k : ℝ)) ≤ (C.depth : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hic := ic_cost_lower_bound hk hn hε0 hε herr
  have hle1 :
      mutualInfo ((waDist k n).map fun p ↦
          ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2))) ≤
        entropy (leafDistQ C) := by
    have h := mutualInfo_le_entropy_map_snd
      ((waDist k n).map fun p ↦ ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2)))
    have hmap : (((waDist k n).map fun p ↦
        ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2))).map Prod.snd) = leafDistQ C := by
      rw [leafDistQ_eq, distQ_eq, PMF.map_comp, PMF.map_comp]
      rfl
    rwa [hmap] at h
  have hle2 : entropy (leafDistQ C) ≤ Real.logb 2 (C.leafCount : ℝ) := by
    simpa [Fintype.card_fin] using entropy_le_log_card (leafDistQ C)
  have hle3 : Real.logb 2 (C.leafCount : ℝ) ≤ (C.depth : ℝ) := by
    have hlc : (C.leafCount : ℝ) ≤ (2 : ℝ) ^ C.depth := by
      exact_mod_cast NIHProtocol.leafCount_le_two_pow_depth C
    have hpos : (0 : ℝ) < C.leafCount := Nat.cast_pos.mpr (NIHProtocol.leafCount_pos C)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hlc
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

/-- **Theorem 1.2 (`thm: kdisk_rcc`, `introduction.tex:50-52`, small-error form)**:
for `k ≥ 2`, `n ≥ 1`, and `0 ≤ ε < 0.0001`, every public-coin randomized `k`-party NIH protocol
solving `k-UDISJ` with error at most `ε` has communication complexity at least `n / (400 * k)`. -/
theorem kUDISJ_rand_ecomplexity_lower_bound {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 10000)
    (hd : NIHPublicCoin.ecomplexity ε (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) ≤
      d) :
    (n : ℝ) / (400 * (k : ℝ)) ≤ (d : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hyao : NIHProtocol.distributionalComplexity ε (fun x b ↦ kUDISJFun k n x = b)
      (distP k n) ≤ d :=
    (NIHPublicCoin.distributionalComplexity_le_ecomplexity (distP_support_subset_domain)).trans hd
  have hceil : (Nat.ceil ((n : ℝ) / (400 * (k : ℝ))) : ℕ∞) ≤
      NIHProtocol.distributionalComplexity ε (fun x b ↦ kUDISJFun k n x = b) (distP k n) := by
    rw [NIHProtocol.le_distributionalComplexity_iff]
    intro C hC
    have h := kUDISJ_dist_depth_lower_bound hk hn hε0 hε hC
    exact_mod_cast Nat.ceil_le.mpr h
  have hle_nat : Nat.ceil ((n : ℝ) / (400 * (k : ℝ))) ≤ d := by
    exact_mod_cast hceil.trans hyao
  exact (Nat.le_ceil _).trans (by exact_mod_cast hle_nat)

/-- **Theorem 1.2 (`thm: kdisk_rcc`, standard `1/3`-error form)**:
via majority amplification (`r = 79`, `(8/9)^79 < 0.0001`), every public-coin randomized `k`-party
NIH protocol solving `k-UDISJ` with error at most `1 / 3` communicates at least `n / (63200 * k)`
bits (`Ω(n / k)`). -/
theorem kUDISJ_rand_one_third_lower_bound {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hd : NIHPublicCoin.ecomplexity (1 / 3) (fun x b ↦ kUDISJFun k n x = b)
        (kUDISJDomain k n) ≤ d) :
    (n : ℝ) / (63200 * (k : ℝ)) ≤ (d : ℝ) := by
  have hamp := NIHPublicCoin.ecomplexity_le_two_mul_mul
    (X := fun _ : Fin k ↦ Fin n → Bool) (f := kUDISJFun k n) (A := kUDISJDomain k n)
    (ε := 1 / 3) (by norm_num) 79
  have hle : NIHPublicCoin.ecomplexity ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 79)
      (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) ≤ (158 * d : ℕ) := by
    calc _ ≤ 2 * 79 * NIHPublicCoin.ecomplexity (1 / 3)
            (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) := hamp
      _ ≤ 2 * 79 * (d : ℕ∞) := mul_le_mul_of_nonneg_left hd bot_le
      _ = (158 * d : ℕ) := by push_cast; ring
  have hε_lt : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 79 < 1 / 10000 := by norm_num
  have hlow := kUDISJ_rand_ecomplexity_lower_bound hk hn (by positivity) hε_lt hle
  push_cast at hlow
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1 : (n : ℝ) / (400 * (k : ℝ)) / 158 ≤ (d : ℝ) := by linarith
  have h2 : (n : ℝ) / (63200 * (k : ℝ)) = (n : ℝ) / (400 * (k : ℝ)) / 158 := by ring
  linarith

/-- **Theorem 1.2 (`thm: kdisk_rcc`, general constant-error form)**:
for any constant `ε < 1 / 2`, there exists `c > 0` such that for all `k ≥ 2` and `n ≥ 1`, every
public-coin randomized `k`-party NIH protocol solving `k-UDISJ` with error at most `ε` has
communication complexity at least `c * (n / k)`. -/
theorem kUDISJ_rand_const_error_lower_bound {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n d : ℕ), 2 ≤ k → 1 ≤ n →
      NIHPublicCoin.ecomplexity ε (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) ≤ d →
      c * ((n : ℝ) / (k : ℝ)) ≤ (d : ℝ) := by
  by_cases hε0 : ε ≤ 0
  · refine ⟨1 / 400, by norm_num, fun k n d hk hn hd ↦ ?_⟩
    have hd0 := (NIHPublicCoin.ecomplexity_anti hε0).trans hd
    have hlow := kUDISJ_rand_ecomplexity_lower_bound hk hn le_rfl (by norm_num) hd0
    linarith [show (1 / 400 : ℝ) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (400 * (k : ℝ)) by ring]
  · push Not at hε0
    set q : ℝ := 4 * ε * (1 - ε)
    have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
    have hq1 : q < 1 := by
      dsimp [q]
      have : (2 * ε - 1) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
      nlinarith
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 10000) hq1
    have hr1 : 1 ≤ max r 1 := le_max_right r 1
    set r' := max r 1
    have hr' : q ^ r' < 1 / 10000 :=
      (pow_le_pow_of_le_one hq0 hq1.le (le_max_left r 1)).trans_lt hr
    refine ⟨1 / (800 * (r' : ℝ)), by positivity, fun k n d hk hn hd ↦ ?_⟩
    have hamp := NIHPublicCoin.ecomplexity_le_two_mul_mul
      (X := fun _ : Fin k ↦ Fin n → Bool) (f := kUDISJFun k n) (A := kUDISJDomain k n)
      hε.le r'
    have hle : NIHPublicCoin.ecomplexity (q ^ r')
        (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) ≤ (2 * r' * d : ℕ) := by
      calc _ ≤ 2 * r' * NIHPublicCoin.ecomplexity ε
              (fun x b ↦ kUDISJFun k n x = b) (kUDISJDomain k n) := hamp
        _ ≤ 2 * r' * (d : ℕ∞) := mul_le_mul_of_nonneg_left hd bot_le
        _ = (2 * r' * d : ℕ) := by push_cast; ring
    have hlow := kUDISJ_rand_ecomplexity_lower_bound hk hn (pow_nonneg hq0 r') hr' hle
    push_cast at hlow
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hr'_pos : (0 : ℝ) < r' := Nat.cast_pos.mpr (by omega)
    have hrew : 1 / (800 * (r' : ℝ)) * ((n : ℝ) / (k : ℝ)) =
        (n : ℝ) / (400 * (k : ℝ)) / (2 * (r' : ℝ)) := by ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith

/-- Non-degenerate joint-hypothesis witness for Theorem 1.2 (`kUDISJ_rand_one_third_lower_bound`):
at `k = 2`, `n = 4`, there is a finite-depth public-coin NIH protocol (namely the trivial
deterministic protocol where all parties reveal all bits) solving `2-UDISJ` on `Fin 4` with error
`≤ 1 / 3` and depth `≤ 8`. -/
theorem kUDISJ_rand_lower_bound_witness :
    2 ≤ 2 ∧ 1 ≤ 4 ∧
      NIHPublicCoin.ecomplexity (1 / 3) (fun x b ↦ kUDISJFun 2 4 x = b)
        (kUDISJDomain 2 4) ≤ 8 := by
  refine ⟨le_rfl, by omega, ?_⟩
  let bitProto (idx : Fin 8) : NIHProtocol (fun _ : Fin 2 ↦ Fin 4 → Bool) Bool :=
    .speak ⟨idx.val / 4, by omega⟩ (fun v ↦ v ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩)
      (.output false) (.output true)
  let p : NIHProtocol (fun _ : Fin 2 ↦ Fin 4 → Bool) Bool :=
    NIHProtocol.runAll bitProto fun bits ↦
      kUDISJFun 2 4 fun j m ↦ bits ⟨j.val * 4 + m.val, by omega⟩
  have hp_run (x : Fin 2 → Fin 4 → Bool) : p.run x = kUDISJFun 2 4 x := by
    rw [NIHProtocol.run_runAll]
    congr 1
    funext j m
    simp only [bitProto, NIHProtocol.run_speak]
    have hdiv : (j.val * 4 + m.val) / 4 = j.val := by omega
    have hmod : (j.val * 4 + m.val) % 4 = m.val := by omega
    have hj : (⟨(j.val * 4 + m.val) / 4, by omega⟩ : Fin 2) = j := Fin.ext hdiv
    have hm : (⟨(j.val * 4 + m.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = m := Fin.ext hmod
    rw [hj, hm]
    cases x j m <;> simp [NIHProtocol.run_output]
  have hp_dep : p.depth ≤ 8 := by
    simpa using NIHProtocol.depth_runAll_le_mul (ps := bitProto) (d := 1) _ fun idx ↦ by
      simp [bitProto, NIHProtocol.depth_speak, NIHProtocol.depth_output]
  have hle : NIHPublicCoin.ecomplexity (1 / 3) (fun x b ↦ kUDISJFun 2 4 x = b)
      (kUDISJDomain 2 4) ≤ p.depth :=
    NIHPublicCoin.ecomplexity_le_depth_of_solves
      (NIHProtocol.solves_iff.mpr fun x _ ↦ (hp_run x).symm) (by norm_num)
  exact hle.trans (by exact_mod_cast hp_dep)

end MainRandTheorem

end Papers.arxiv_2309_13517
