module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.Codes
public import Papers.arxiv_2303_15346.Models
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 1 Decoding Analysis (Lemmas `lem:notintersect` and `lem:Rdecode`)

This module formalizes Section 4 (Lemmas `lem:notintersect`, `lem:Rdecode`, and `lem:decode`) of
Peter Davies, *"Optimal Message-Passing with Noisy Beeps"* (`arXiv:2303.15346`), analyzing the two
phases of Algorithm `alg:beepsim` for simulating a single `Broadcast CONGEST` round in the noisy
beeping model.

## Main definitions

* `closedNeighborFinset`: inclusive neighborhood $N[v] = \{v\} \cup N(v)$ (`main.tex:296`).
* `phase1Noiseless`, `phase1Decode`: Phase 1 noiseless string $x_v$ and decoded set $\tilde{R}_v$
  (`main.tex:294, 313`).
* `phase2Noiseless`, `phase2Decode`, `phase2DecodeStrictNeighbors`: Phase 2 noiseless string $y_v$
  and nearest-codeword decoding of neighbor messages (`main.tex:385`).
* `cEpsThreshold`: explicit constant $c_\varepsilon$ depending only on the noise rate
  $\varepsilon \in [0, 1/2)$.

## Main results

* `lem_notintersect`: Lemma `lem:notintersect` (`main.tex:298`) — with probability at least
  $1 - n^{3 - c_\varepsilon \gamma}$, all random codewords $r_u$ are distinct and no $C(r)$
  $5 c_\varepsilon \gamma \lceil \log_2 n \rceil$-intersects $\bigvee_{r_u \in R_v \setminus \{r\}}
  C(r_u)$.
* `lem_Rdecode` & `lem_Rdecode_exists`: Lemma `lem:Rdecode` (`main.tex:317`) — with probability at
  least $1 - n^{4 - c_\varepsilon \gamma}$, $\tilde{R}_v = R_v$ for all nodes $v$.
* `lem_decode` & `lem_decode_exists`: Lemma `lem:decode` (`main.tex:378`) — with probability at
  least $1 - n^{\gamma + 6 - c_\varepsilon \gamma}$, every node $v$ correctly decodes the exact
  multiset of messages from all its neighbors.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-! ### Inclusive Neighborhoods and Phase 1 / Phase 2 Decoding Operations -/

/-- Inclusive (closed) neighborhood `N[v] = {v} ∪ N(v)` of a vertex `v` in `G` (`main.tex:296`). -/
def closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

@[simp] theorem mem_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} :
    u ∈ closedNeighborFinset G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNeighborFinset, SimpleGraph.mem_neighborFinset]

theorem card_closedNeighborFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    (closedNeighborFinset G v).card ≤ Δ + 1 := by
  have h1 : (closedNeighborFinset G v).card ≤ (G.neighborFinset v).card + 1 :=
    Finset.card_insert_le v (G.neighborFinset v)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  exact h1.trans (Nat.add_le_add_right (hΔ v) 1)

theorem erase_self_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNeighborFinset G v).erase v = G.neighborFinset v := by
  rw [closedNeighborFinset, Finset.erase_insert]
  simp [SimpleGraph.mem_neighborFinset]

/-- Noiseless string `x_v = ⋁_{u ∈ N[v]} C(r_u)` heard by node `v` in Phase 1 (`main.tex:294`). -/
def phase1Noiseless {V : Type*} [Fintype V] [DecidableEq V] {aC bC : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : BitString aC → BitString bC) (r : V → BitString aC) (v : V) : BitString bC :=
  superimpose C ((closedNeighborFinset G v).image r)

theorem phase1Noiseless_eq_noiselessHeard {V : Type*} [Fintype V] [DecidableEq V] {aC bC : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : BitString aC → BitString bC) (r : V → BitString aC) (v : V) (j : Fin bC) :
    phase1Noiseless G C r v j = noiselessHeard G (fun u ↦ C (r u) j) v := by
  apply Bool.eq_iff_iff.mpr
  rw [phase1Noiseless, superimpose_apply_eq_true, noiselessHeard_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hCs⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rcases (mem_closedNeighborFinset G).mp hu with rfl | hadj
    · exact Or.inl hCs
    · exact Or.inr ⟨u, hadj, hCs⟩
  · rintro (hv | ⟨u, hadj, hu⟩)
    · exact ⟨r v, Finset.mem_image_of_mem r ((mem_closedNeighborFinset G).mpr (Or.inl rfl)), hv⟩
    · exact ⟨r u, Finset.mem_image_of_mem r ((mem_closedNeighborFinset G).mpr (Or.inr hadj)), hu⟩

/-- Phase 1 decoded set `R~_v` of beep-code strings not `((2 ε + 1)/4) c_ε^2 γ ℓ`-intersecting
`¬ x~_v` (`main.tex:313`). -/
noncomputable def phase1Decode {aC bC : ℕ} (C : BitString aC → BitString bC)
    (ε : ℝ) (L : ℕ) (xTilde : BitString bC) : Finset (BitString aC) :=
  by
    classical
    exact Finset.univ.filter fun s ↦
      ¬ dIntersects ((2 * ε + 1) / 4 * (L : ℝ)) (C s) (bitNot xTilde)

/-- Explicit threshold on `c_ε` sufficient for `lem:distcode`, `lem:Rdecode`, and `lem:decode`
for any noise parameter `ε ∈ [0, 1/2)`. -/
noncomputable def cEpsThreshold (ε : ℝ) : ℕ :=
  max 108 (Nat.ceil (144 / (1 - 2 * ε) ^ 2))

theorem cEpsThreshold_pos (ε : ℝ) : 0 < cEpsThreshold ε :=
  lt_of_lt_of_le (by norm_num) (le_max_left 108 _)

theorem le_cEpsThreshold_108 (ε : ℝ) : 108 ≤ cEpsThreshold ε :=
  le_max_left 108 _

theorem le_cEpsThreshold_div {ε : ℝ} {cε : ℕ} (hc : cEpsThreshold ε ≤ cε) :
    144 / (1 - 2 * ε) ^ 2 ≤ (cε : ℝ) := by
  have h1 : Nat.ceil (144 / (1 - 2 * ε) ^ 2) ≤ cε := (le_max_right 108 _).trans hc
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)

/-! ### Helper Lemmas for Product Distributions and Exponentials -/

section Helpers

/-- Restricting an i.i.d. product PMF along an injection `f : κ ↪ ι` yields the i.i.d. product PMF
on `κ`. -/
theorem pi_map_comp_embedding {ι κ β : Type*} [Fintype ι] [Fintype κ] [Finite β]
    (p : PMF β) (f : κ ↪ ι) :
    (Cslib.Probability.PMF.pi (fun _ : ι ↦ p)).map (fun g k ↦ g (f k)) =
      Cslib.Probability.PMF.pi (fun _ : κ ↦ p) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  let e : (ι → β) ≃ (κ → β) × ({i : ι // ¬ ∃ k : κ, f k = i} → β) :=
    { toFun := fun g ↦ (fun k ↦ g (f k), fun i ↦ g i.1)
      invFun := fun q i ↦
        if h : ∃ k : κ, f k = i then q.1 (Classical.choose h) else q.2 ⟨i, h⟩
      left_inv := fun g ↦ by
        funext i
        dsimp only
        by_cases h : ∃ k : κ, f k = i
        · rw [dite_eq_left h, Classical.choose_spec h]
        · rw [dite_eq_right fun hc ↦ h hc]
      right_inv := fun ⟨a, b⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext k
          dsimp only
          have hk : ∃ k' : κ, f k' = f k := ⟨k, rfl⟩
          rw [dite_eq_left hk]
          exact congrArg a (f.injective (Classical.choose_spec hk))
        · funext i
          dsimp only
          rw [dite_eq_right fun hc ↦ i.2 hc] }
  have hfactor : ∀ q : (κ → β) × ({i : ι // ¬ ∃ k : κ, f k = i} → β),
      Cslib.Probability.PMF.pi (fun _ : ι ↦ p) (e.symm q) =
        Cslib.Probability.PMF.pi (fun _ : κ ↦ p) q.1 *
          Cslib.Probability.PMF.pi (fun _ : {i : ι // ¬ ∃ k : κ, f k = i} ↦ p) q.2 := by
    intro ⟨a, b⟩
    simp only [Cslib.Probability.PMF.pi_apply]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι)
      (fun i ↦ ∃ k : κ, f k = i) (fun i ↦ p (e.symm (a, b) i))).symm
    rw [hsplit]
    congr 1
    · refine Finset.prod_bij (fun i hi ↦ Classical.choose (Finset.mem_filter.mp hi).2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hi₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hi₂).2
        rw [← h1, ← h2, h]
      · intro k _
        refine ⟨f k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, rfl⟩⟩, ?_⟩
        exact f.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ k', f k' = f k))
      · intro i hi
        have hmem : ∃ k : κ, f k = i := (Finset.mem_filter.mp hi).2
        simp only [e, Equiv.coe_fn_symm_mk, dite_eq_left hmem]
    · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro j _
        exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · intro i hi
        have hnot : ¬ ∃ k : κ, f k = i := (Finset.mem_filter.mp hi).2
        simp only [e, Equiv.coe_fn_symm_mk, dite_eq_right fun hc ↦ hnot hc]
  ext a
  rw [PMF.map_apply, tsum_fintype]
  have hsum :
      ∑ g : ι → β, (if a = (fun k ↦ g (f k)) then
          Cslib.Probability.PMF.pi (fun _ : ι ↦ p) g else 0) =
        ∑ q : (κ → β) × ({i : ι // ¬ ∃ k : κ, f k = i} → β),
          if a = q.1 then Cslib.Probability.PMF.pi (fun _ : ι ↦ p) (e.symm q) else 0 :=
    Fintype.sum_equiv e _ _ fun g ↦ by
      have hfst : (e g).1 = (fun k ↦ g (f k)) := rfl
      rw [hfst, e.symm_apply_apply]
  trans (∑ q : (κ → β) × ({i : ι // ¬ ∃ k : κ, f k = i} → β),
      if a = q.1 then Cslib.Probability.PMF.pi (fun _ : ι ↦ p) (e.symm q) else 0)
  · convert hsum
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, hfactor]
    rw [← Finset.mul_sum]
    have htsum : ∑ b : {i : ι // ¬ ∃ k : κ, f k = i} → β,
        Cslib.Probability.PMF.pi (fun _ : {i : ι // ¬ ∃ k : κ, f k = i} ↦ p) b = 1 :=
      (tsum_fintype _).symm.trans
        (Cslib.Probability.PMF.pi (fun _ : {i : ι // ¬ ∃ k : κ, f k = i} ↦ p)).tsum_coe
    rw [htsum, mul_one]
  · intro a' _ ha'
    simp [Ne.symm ha']
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Restricting `bscNoise ε` along an injection `f : κ ↪ ι` yields `bscNoise ε` on `κ`. -/
theorem bscNoise_map_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ε : I) (f : κ ↪ ι) :
    (bscNoise (ι := ι) ε).map (fun η k ↦ η (f k)) = bscNoise (ι := κ) ε := by
  rw [bscNoise_eq_pi, bscNoise_eq_pi]
  exact pi_map_comp_embedding (Cslib.Probability.PMF.coin ε) f

/-- `exp (-2 a) ≤ 2 ^ (-2 a)` since `2 < e`. -/
theorem exp_neg_two_mul_le_two_zpow {a : ℕ} :
    Real.exp (-(2 * (a : ℝ))) ≤ (2 : ℝ) ^ (-(2 * a : ℤ)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    linarith
  have hpow : (2 : ℝ) ^ (2 * a) ≤ Real.exp (2 * (a : ℝ)) := by
    calc (2 : ℝ) ^ (2 * a) ≤ (Real.exp 1) ^ (2 * a) :=
          pow_le_pow_left₀ (by norm_num) h2e (2 * a)
      _ = Real.exp (2 * (a : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  rw [Real.exp_neg]
  have hz : (2 : ℝ) ^ (-(2 * a : ℤ)) = ((2 : ℝ) ^ (2 * a))⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [hz]
  exact inv_anti₀ (by positivity) hpow

/-- For `n ≥ 1` and `n ≤ 2 ^ ℓ`, `2 ^ (-k * ℓ) ≤ n ^ (-k)`. -/
theorem two_zpow_neg_mul_le_nat_zpow {n ℓ k : ℕ} (hn : 1 ≤ n) (hℓ : n ≤ 2 ^ ℓ) :
    (2 : ℝ) ^ (-(k * ℓ : ℤ)) ≤ (n : ℝ) ^ (-(k : ℤ)) := by
  have hle : (n : ℝ) ^ k ≤ (2 : ℝ) ^ (k * ℓ) := by
    rw [mul_comm, pow_mul]
    have hnℓ : (n : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hℓ
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) hnℓ k
  have hz1 : (2 : ℝ) ^ (-(k * ℓ : ℤ)) = ((2 : ℝ) ^ (k * ℓ))⁻¹ := by
    rw [zpow_neg]
    norm_cast
  have hz2 : (n : ℝ) ^ (-(k : ℤ)) = ((n : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [hz1, hz2]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  exact inv_anti₀ hn_pos hle

end Helpers

/-! ### Lemma `lem:notintersect` (`main.tex:298`) -/

section NotIntersect

/-- The good event of Lemma `lem:notintersect`: all nodes choose distinct random strings, and for
every node `v` and every string `s`, `C(s)` does not `5 c_ε γ ℓ`-intersect
`⋁_{r_u ∈ R_v \ {s}} C(r_u)`. -/
def GoodNotIntersect {V : Type*} [Fintype V] [DecidableEq V] {aC bC : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : BitString aC → BitString bC) (r : V → BitString aC) : Prop :=
  Function.Injective r ∧
  ∀ (v : V) (s : BitString aC),
    ¬ dIntersects (5 * (aC : ℝ)) (C s)
      (superimpose C (((closedNeighborFinset G v).image r).erase s))

theorem GoodNotIntersect.injective {V : Type*} [Fintype V] [DecidableEq V] {aC bC : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : BitString aC → BitString bC}
    {r : V → BitString aC} (hr : GoodNotIntersect G C r) : Function.Injective r :=
  hr.1

theorem GoodNotIntersect.not_dIntersects {V : Type*} [Fintype V] [DecidableEq V] {aC bC : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : BitString aC → BitString bC}
    {r : V → BitString aC} (hr : GoodNotIntersect G C r) (v : V) (s : BitString aC) :
    ¬ dIntersects (5 * (aC : ℝ)) (C s)
      (superimpose C (((closedNeighborFinset G v).image r).erase s)) :=
  hr.2 v s

private theorem choose_mul_descFactorial_eq (m k d : ℕ) (hdk : d ≤ k) :
    m.choose k * k.descFactorial d = m.descFactorial d * (m - d).choose (k - d) := by
  have h1 := Nat.choose_mul hdk (n := m)
  have h2 := congrArg (· * d.factorial) h1
  calc m.choose k * k.descFactorial d
      = m.choose k * (d.factorial * k.choose d) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (m.choose k * k.choose d) * d.factorial := by ring
    _ = (m.choose d * (m - d).choose (k - d)) * d.factorial := h2
    _ = (d.factorial * m.choose d) * (m - d).choose (k - d) := by ring
    _ = m.descFactorial d * (m - d).choose (k - d) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]

private theorem prob_badMaps_le {U : Type*} [Fintype U] [DecidableEq U] {aC k c bC : ℕ}
    (C : BitString aC → BitString bC) (hC : IsBeepCode aC k (1 / (c : ℝ)) bC C)
    (hδt : 5 * (1 / (c : ℝ)) ^ 2 * (bC : ℝ) / (k : ℝ) = 5 * (aC : ℝ))
    (hkM : 2 * k ≤ 2 ^ aC) (hdk : Fintype.card U ≤ k) (s : BitString aC) :
    ((Cslib.Probability.PMF.uniformOfFintype (U → BitString aC)).toOuterMeasure
      {f : U → BitString aC |
        Function.Injective f ∧ s ∉ Finset.univ.image f ∧
        dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (Finset.univ.image f))}).toReal ≤
          2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let M := 2 ^ aC
  let d := Fintype.card U
  let B := badBeepSubsets aC k (1 / (c : ℝ)) bC C
  let BadFor : Finset (Finset (BitString aC)) :=
    ((Finset.univ : Finset (BitString aC)).erase s).powersetCard k |>.filter fun S ↦
      dIntersects (5 * (aC : ℝ)) (superimpose C S) (C s)
  have hBadFor_sub : BadFor ⊆ B := by
    intro S hS
    simp only [BadFor, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [mem_badBeepSubsets_iff]
    refine ⟨hS.1.2, s, ?_, hδt.symm ▸ hS.2⟩
    intro hsS
    exact (Finset.mem_erase.mp (hS.1.1 hsS)).1 rfl
  let BadMaps : Finset (U → BitString aC) :=
    Finset.univ.filter fun f ↦
      f ∈ {f : U → BitString aC |
        Function.Injective f ∧ s ∉ Finset.univ.image f ∧
        dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (Finset.univ.image f))}
  let Pairs : Finset ((U → BitString aC) × Finset (BitString aC)) :=
    (BadMaps ×ˢ BadFor).filter fun p ↦ Finset.univ.image p.1 ⊆ p.2
  have hlower : BadMaps.card * (M - 1 - d).choose (k - d) ≤ Pairs.card := by
    have hsum : Pairs.card = ∑ f ∈ BadMaps,
        (BadFor.filter fun S ↦ Finset.univ.image f ⊆ S).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc BadMaps.card * (M - 1 - d).choose (k - d)
        = ∑ _f ∈ BadMaps, (M - 1 - d).choose (k - d) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ BadMaps, (BadFor.filter fun S ↦ Finset.univ.image f ⊆ S).card := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have hf' : Function.Injective f ∧ s ∉ Finset.univ.image f ∧
              dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (Finset.univ.image f)) :=
            (Finset.mem_filter.mp hf).2
          let R := Finset.univ.image f
          have hRcard : R.card = d := by
            rw [Finset.card_image_of_injective _ hf'.1, Finset.card_univ]
          have hRsub : R ⊆ Finset.univ.erase s := fun z hz ↦
            Finset.mem_erase.mpr ⟨fun hzs ↦ hf'.2.1 (hzs ▸ hz), Finset.mem_univ z⟩
          let avail := (Finset.univ.erase s) \ R
          have havail : avail.card = M - 1 - d := by
            rw [Finset.card_sdiff_of_subset hRsub, Finset.card_erase_of_mem (Finset.mem_univ s),
              Finset.card_univ, Cslib.BitString.card, hRcard]
          rw [← havail, ← Finset.card_powersetCard (k - d) avail]
          refine Finset.card_le_card_of_injOn (fun T ↦ R ∪ T) ?_ ?_
          · intro T hT
            rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
            have hdisj : Disjoint R T := Disjoint.mono_right hT.1 disjoint_sdiff_self_right
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, Finset.subset_union_left⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
            · exact Finset.union_subset hRsub (hT.1.trans Finset.sdiff_subset)
            · rw [Finset.card_union_of_disjoint hdisj, hRcard, hT.2, Nat.add_sub_cancel' hdk]
            · rw [dIntersects_comm]
              exact dIntersects_superimpose_mono C Finset.subset_union_left (C s) hf'.2.2
          · intro T₁ hT₁ T₂ hT₂ heq
            rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
            have h1 : Disjoint R T₁ := Disjoint.mono_right hT₁.1 disjoint_sdiff_self_right
            have h2 : Disjoint R T₂ := Disjoint.mono_right hT₂.1 disjoint_sdiff_self_right
            have h12 : R ∪ T₁ = R ∪ T₂ := heq
            have hs1 : (R ∪ T₁) \ R = T₁ := Finset.union_sdiff_cancel_left h1
            have hs2 : (R ∪ T₂) \ R = T₂ := Finset.union_sdiff_cancel_left h2
            rw [← hs1, ← hs2, h12]
  have hupper : Pairs.card ≤ B.card * k.descFactorial d := by
    have hsum : Pairs.card = ∑ S ∈ BadFor,
        (BadMaps.filter fun f ↦ Finset.univ.image f ⊆ S).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ S ∈ BadFor, (BadMaps.filter fun f ↦ Finset.univ.image f ⊆ S).card
        ≤ ∑ _S ∈ BadFor, k.descFactorial d := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hSk : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          have hle : (BadMaps.filter fun f ↦ Finset.univ.image f ⊆ S).card ≤
              Fintype.card (U ↪ S) := by
            by_cases hemp : (BadMaps.filter fun f ↦ Finset.univ.image f ⊆ S).Nonempty
            · let embOf : (f : U → BitString aC) →
                  f ∈ BadMaps.filter (fun f ↦ Finset.univ.image f ⊆ S) → (U ↪ S) :=
                fun f hf ↦
                  let hf' := Finset.mem_filter.mp hf
                  let hbm : Function.Injective f := ((Finset.mem_filter.mp hf'.1).2).1
                  ⟨fun u ↦ ⟨f u, hf'.2 (Finset.mem_image_of_mem f (Finset.mem_univ u))⟩,
                    fun _ _ h ↦ hbm (congrArg Subtype.val h)⟩
              obtain ⟨f₀, hf₀⟩ := hemp
              have hinj : ∀ f₁ h₁ f₂ h₂, embOf f₁ h₁ = embOf f₂ h₂ → f₁ = f₂ := by
                intro f₁ h₁ f₂ h₂ heq
                funext u
                exact congrArg Subtype.val (DFunLike.congr_fun heq u)
              rw [← Finset.card_univ]
              exact Finset.card_le_card_of_injOn (fun f ↦
                if h : f ∈ BadMaps.filter (fun f ↦ Finset.univ.image f ⊆ S) then embOf f h
                else embOf f₀ hf₀)
                (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
                (fun f₁ hf₁ f₂ hf₂ heq ↦ by
                  have h1 := Finset.mem_coe.mp hf₁
                  have h2 := Finset.mem_coe.mp hf₂
                  dsimp only at heq
                  rw [dite_eq_left h1, dite_eq_left h2] at heq
                  exact hinj f₁ h1 f₂ h2 heq)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
              exact Nat.zero_le _
          have hcard_emb : Fintype.card (U ↪ S) = k.descFactorial d := by
            rw [Fintype.card_embedding_eq, Fintype.card_coe, hSk]
          exact hle.trans_eq hcard_emb
      _ = BadFor.card * k.descFactorial d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B.card * k.descFactorial d := Nat.mul_le_mul_right _ (Finset.card_le_card hBadFor_sub)
  have hM1 : 1 ≤ M := Nat.one_le_pow aC 2 (by omega)
  have hchoose_pos : 0 < (M - 1 - d).choose (k - d) := by
    apply Nat.choose_pos
    omega
  have hmain_nat : BadMaps.card * (M - 1).choose k ≤ B.card * M ^ d := by
    have hmul : BadMaps.card * (M - 1).choose k * (M - 1 - d).choose (k - d) ≤
        B.card * (M - 1).descFactorial d * (M - 1 - d).choose (k - d) := by
      calc BadMaps.card * (M - 1).choose k * (M - 1 - d).choose (k - d)
          = (BadMaps.card * (M - 1 - d).choose (k - d)) * (M - 1).choose k := by ring
        _ ≤ (B.card * k.descFactorial d) * (M - 1).choose k :=
            Nat.mul_le_mul_right _ (hlower.trans hupper)
        _ = B.card * ((M - 1).choose k * k.descFactorial d) := by ring
        _ = B.card * ((M - 1).descFactorial d * (M - 1 - d).choose (k - d)) := by
            rw [choose_mul_descFactorial_eq (M - 1) k d hdk]
        _ = B.card * (M - 1).descFactorial d * (M - 1 - d).choose (k - d) := by ring
    have hcancel := Nat.le_of_mul_le_mul_right hmul hchoose_pos
    exact hcancel.trans (Nat.mul_le_mul_left _
      ((Nat.descFactorial_le_pow (M - 1) d).trans (Nat.pow_le_pow_left (Nat.sub_le M 1) d)))
  have hMchoose : M * (M - 1).choose k = (M - k) * M.choose k := by
    have h1 := Nat.choose_mul_succ_eq (M - 1) k
    have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM1
    rw [hMsub] at h1
    linarith
  have hMk_pos : 0 < (M - k : ℕ) := by omega
  have hMk_ge : M ≤ 2 * (M - k) := by omega
  have hM_choose_pos : 0 < (M - 1).choose k := Nat.choose_pos (by omega)
  have hcard_fun : (Fintype.card (U → BitString aC) : ℝ) = (M : ℝ) ^ d := by
    rw [Fintype.card_fun, Cslib.BitString.card]
    simp only [M, d, Nat.cast_pow, Nat.cast_ofNat]
  change (BadMaps.card : ℝ) / (Fintype.card (U → BitString aC) : ℝ) ≤ _
  rw [hcard_fun]
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  rw [div_le_iff₀ hM_pos]
  have hR1 : (BadMaps.card : ℝ) * ((M - 1).choose k : ℝ) ≤ (B.card : ℝ) * (M : ℝ) ^ d := by
    exact_mod_cast hmain_nat
  have hR2 : (B.card : ℝ) ≤ (M.choose k : ℝ) * (2 : ℝ) ^ (-(2 * aC : ℤ)) :=
    hC.card_badBeepSubsets_le
  have hR3 : (M.choose k : ℝ) ≤ 2 * ((M - 1).choose k : ℝ) := by
    have hnat : (M - k) * M.choose k ≤ (M - k) * (2 * (M - 1).choose k) := by
      calc (M - k) * M.choose k = M * (M - 1).choose k := hMchoose.symm
        _ ≤ (2 * (M - k)) * (M - 1).choose k := Nat.mul_le_mul_right _ hMk_ge
        _ = (M - k) * (2 * (M - 1).choose k) := by ring
    exact_mod_cast Nat.le_of_mul_le_mul_left hnat hMk_pos
  have hch_pos : (0 : ℝ) < ((M - 1).choose k : ℝ) := Nat.cast_pos.mpr hM_choose_pos
  have hmul_le : (BadMaps.card : ℝ) * ((M - 1).choose k : ℝ) ≤
      (2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) * (M : ℝ) ^ d) * ((M - 1).choose k : ℝ) := by
    calc (BadMaps.card : ℝ) * ((M - 1).choose k : ℝ)
        ≤ (B.card : ℝ) * (M : ℝ) ^ d := hR1
      _ ≤ ((M.choose k : ℝ) * (2 : ℝ) ^ (-(2 * aC : ℤ))) * (M : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hR2 hM_pos.le
      _ ≤ ((2 * ((M - 1).choose k : ℝ)) * (2 : ℝ) ^ (-(2 * aC : ℤ))) * (M : ℝ) ^ d := by
          gcongr
      _ = (2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) * (M : ℝ) ^ d) * ((M - 1).choose k : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul_le hch_pos

/-- **Lemma `lem:notintersect`** (`main.tex:298`): with probability at least `1 - n^(3 - c_ε γ)`,
all nodes choose distinct random strings and for every node `v` and every string `s`, `C(s)` does
not `5 c_ε γ ℓ`-intersect `⋁_{r_u ∈ R_v \ {s}} C(r_u)` (where `ℓ = Nat.clog 2 n`). -/
theorem lem_notintersect {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ γ cε : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (hn : 1 ≤ Fintype.card V) (hΔn : Δ + 1 ≤ Fintype.card V) (hcε : 0 < cε)
    (C : BitString (cε * γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hC : IsBeepCode (cε * γ * Nat.clog 2 (Fintype.card V)) (Δ + 1) (1 / (cε : ℝ))
      (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) C) :
    1 - (Fintype.card V : ℝ) ^ (3 - (cε * γ : ℤ)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype
          (V → BitString (cε * γ * Nat.clog 2 (Fintype.card V)))).toOuterMeasure
        {r | GoodNotIntersect G C r}).toReal := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let aC := cε * γ * ℓ
  let bC := cε ^ 2 * (Δ + 1) * aC
  let μ := Cslib.Probability.PMF.uniformOfFintype (V → BitString aC)
  -- Trivial cases: `n = 1` or `cε * γ ≤ 3` give `1 - n^(3 - cε * γ) ≤ 0`.
  by_cases htriv : n = 1 ∨ cε * γ ≤ 3
  · have hle0 : 1 - (n : ℝ) ^ (3 - (cε * γ : ℤ)) ≤ 0 := by
      rcases htriv with hn1 | hcg3
      · rw [hn1, Nat.cast_one, one_zpow, sub_self]
      · have hexp : 0 ≤ (3 - (cε * γ : ℤ)) := by omega
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hexp
        rw [hm, zpow_natCast]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith [one_le_pow₀ hn1 (n := m)]
    exact hle0.trans ENNReal.toReal_nonneg
  push Not at htriv
  obtain ⟨hn_ne1, hcg4⟩ := htriv
  have hn2 : 2 ≤ n := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.clog_pos (by omega) (by omega)
  have hn_le_2ℓ : n ≤ 2 ^ ℓ := Nat.le_pow_clog (by omega) n
  have hℓ_le_aC : ℓ + 1 ≤ aC := by
    have h1 : 4 * ℓ ≤ cε * γ * ℓ := Nat.mul_le_mul_right ℓ hcg4
    omega
  have hkM : 2 * (Δ + 1) ≤ 2 ^ aC := by
    calc 2 * (Δ + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hΔn
      _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 hn_le_2ℓ
      _ = 2 ^ (ℓ + 1) := by rw [pow_succ']
      _ ≤ 2 ^ aC := Nat.pow_le_pow_right (by omega) hℓ_le_aC
  have hδt : 5 * (1 / (cε : ℝ)) ^ 2 * (bC : ℝ) / ((Δ + 1 : ℕ) : ℝ) = 5 * (aC : ℝ) := by
    have hc0 : (cε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcε.ne'
    have hk0 : ((Δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [bC, Nat.cast_mul, Nat.cast_pow]
    field_simp
  -- Part 1: probability that `r` is not injective is `≤ (n.choose 2) * 2^(-aC)`.
  have hNonInj :
      (μ.toOuterMeasure {r : V → BitString aC | ¬ Function.Injective r}).toReal ≤
        ((n.choose 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by
    have hsub : {r : V → BitString aC | ¬ Function.Injective r} ⊆
        ⋃ p ∈ (Finset.univ : Finset V).powersetCard 2,
          {r : V → BitString aC | ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ r u = r v} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hr
      obtain ⟨u, v, huv, hne⟩ := hr
      refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ {u, v},
        Finset.card_pair hne⟩) ?_
      exact ⟨u, Finset.mem_insert_self u {v}, v,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hne, huv⟩
    calc (μ.toOuterMeasure {r | ¬ Function.Injective r}).toReal
        ≤ (μ.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset V).powersetCard 2,
            {r | ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ r u = r v})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub)
      _ ≤ ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
            (μ.toOuterMeasure {r | ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ r u = r v}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset V).powersetCard 2, (2 : ℝ) ^ (-(aC : ℤ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
          have hset : {r : V → BitString aC |
                ∃ a ∈ ({u, v} : Finset V), ∃ b ∈ ({u, v} : Finset V), a ≠ b ∧ r a = r b} =
              {r : V → BitString aC | r u = r v} := by
            ext r
            simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨a, rfl | rfl, b, rfl | rfl, hab, hr⟩
              · exact absurd rfl hab
              · exact hr
              · exact hr.symm
              · exact absurd rfl hab
            · intro h; exact ⟨u, Or.inl rfl, v, Or.inr rfl, huv, h⟩
          rw [hset]
          have hres : μ.map (fun r ↦ (r u, r v)) =
              Cslib.Probability.PMF.uniformOfFintype (BitString aC × BitString aC) := by
            let f : Fin 2 ↪ V := ⟨fun i ↦ if i = 0 then u else v, fun i j h ↦ by
              fin_cases i <;> fin_cases j <;> simp_all⟩
            have h1 := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding
              (α := BitString aC) f
            let e2 : (Fin 2 → BitString aC) ≃ BitString aC × BitString aC :=
              { toFun := fun g ↦ (g 0, g 1)
                invFun := fun q i ↦ if i = 0 then q.1 else q.2
                left_inv := fun g ↦ by funext i; fin_cases i <;> rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            have hcomp : (fun r : V → BitString aC ↦ (r u, r v)) = e2 ∘ (fun r i ↦ r (f i)) := by
              funext r; rfl
            rw [hcomp, ← PMF.map_comp, h1]
            ext q
            simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
            rw [tsum_eq_single (e2.symm q)]
            · simp [Fintype.card_congr e2]
            · intro g hg
              exact ite_eq_right fun h ↦ hg (by rw [h, e2.symm_apply_apply])
          have hpre : {r : V → BitString aC | r u = r v} =
              (fun r ↦ (r u, r v)) ⁻¹' {q : BitString aC × BitString aC | q.1 = q.2} := rfl
          rw [hpre, ← PMF.toOuterMeasure_map_apply, hres,
            Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
          have hdiag : (Finset.univ.filter fun q : BitString aC × BitString aC ↦
              q ∈ {q : BitString aC × BitString aC | q.1 = q.2}).card = 2 ^ aC := by
            have hbij : (Finset.univ.filter fun q : BitString aC × BitString aC ↦
                q ∈ {q : BitString aC × BitString aC | q.1 = q.2}).card =
                (Finset.univ : Finset (BitString aC)).card := by
              refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro q₁ hq₁ q₂ hq₂ h
                have h1 : q₁.1 = q₁.2 := (Finset.mem_filter.mp hq₁).2
                have h2 : q₂.1 = q₂.2 := (Finset.mem_filter.mp hq₂).2
                exact Prod.ext h (h1.symm.trans (h.trans h2))
              · intro s _
                exact ⟨(s, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            rw [hbij, Finset.card_univ, Cslib.BitString.card]
          rw [hdiag, Fintype.card_prod, Cslib.BitString.card]
          have hpow : ((2 ^ aC : ℕ) : ℝ) / ((2 ^ aC * 2 ^ aC : ℕ) : ℝ) =
              (2 : ℝ) ^ (-(aC : ℤ)) := by
            have hz : (2 : ℝ) ^ (-(aC : ℤ)) = ((2 : ℝ) ^ aC)⁻¹ := by
              rw [zpow_neg]
              norm_cast
            rw [hz, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hne : (2 : ℝ) ^ aC ≠ 0 := by positivity
            field_simp
          exact hpow.le
      _ = ((n.choose 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  -- Helper: probability that `r|_U` is injective, avoids `s`, and `C s` 5aC-intersects
  -- `∨(C(r(U)))`.
  have hRestrictBound : ∀ (U : Finset V) (_ : U.card ≤ Δ + 1) (s : BitString aC),
      (μ.toOuterMeasure {r : V → BitString aC |
        Function.Injective (U.restrict r) ∧ s ∉ U.image r ∧
        dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (U.image r))}).toReal ≤
          2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
    intro U hUk s
    have hpre : {r : V → BitString aC |
          Function.Injective (U.restrict r) ∧ s ∉ U.image r ∧
          dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (U.image r))} =
        U.restrict ⁻¹' {f : U → BitString aC |
          Function.Injective f ∧ s ∉ Finset.univ.image f ∧
          dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (Finset.univ.image f))} := by
      ext r
      have himg : U.image r = Finset.univ.image (U.restrict r) := by
        ext z
        simp [Finset.restrict]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, himg]
    rw [hpre, ← PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict U]
    have hdk : Fintype.card U ≤ Δ + 1 := by rwa [Fintype.card_coe]
    exact prob_badMaps_le C hC hδt hkM hdk s
  -- Part 2: `r` injective, `s ∉ R_v`, `C s` intersects `∨(C R_v)`.
  let BadOut (v : V) (s : BitString aC) : Set (V → BitString aC) :=
    {r | Function.Injective r ∧ s ∉ (closedNeighborFinset G v).image r ∧
      dIntersects (5 * (aC : ℝ)) (C s) (superimpose C ((closedNeighborFinset G v).image r))}
  have hBadOut :
      (μ.toOuterMeasure (⋃ v : V, ⋃ s : BitString aC, BadOut v s)).toReal ≤
        2 * (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by
    have hunion : (⋃ v : V, ⋃ s : BitString aC, BadOut v s) =
        ⋃ p ∈ (Finset.univ : Finset (V × BitString aC)), BadOut p.1 p.2 := by
      ext r; simp
    rw [hunion]
    calc (μ.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset (V × BitString aC)), BadOut p.1 p.2)).toReal
        ≤ ∑ p : V × BitString aC, (μ.toOuterMeasure (BadOut p.1 p.2)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ _
      _ ≤ ∑ _p : V × BitString aC, 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hsub : BadOut p.1 p.2 ⊆ {r |
              Function.Injective ((closedNeighborFinset G p.1).restrict r) ∧
              p.2 ∉ (closedNeighborFinset G p.1).image r ∧
              dIntersects (5 * (aC : ℝ)) (C p.2)
                (superimpose C ((closedNeighborFinset G p.1).image r))} := by
            intro r hr
            exact ⟨fun a b h ↦ Subtype.ext (hr.1 h), hr.2.1, hr.2.2⟩
          exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μ.toOuterMeasure.mono hsub)).trans
            (hRestrictBound _ (card_closedNeighborFinset_le G hΔ p.1) p.2)
      _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Cslib.BitString.card,
            nsmul_eq_mul]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 : (2 : ℝ) ^ aC * (2 : ℝ) ^ (-(2 * aC : ℤ)) = (2 : ℝ) ^ (-(aC : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            omega
          calc (n : ℝ) * (2 : ℝ) ^ aC * (2 * (2 : ℝ) ^ (-(2 * aC : ℤ)))
              = 2 * (n : ℝ) * ((2 : ℝ) ^ aC * (2 : ℝ) ^ (-(2 * aC : ℤ))) := by ring
            _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by rw [h2]
  -- Part 3: `r` injective, `w ∈ N[v]`, `C (r w)` intersects `∨(C (R_v \ {r w}))`.
  let BadIn (v w : V) : Set (V → BitString aC) :=
    {r | Function.Injective r ∧
      dIntersects (5 * (aC : ℝ)) (C (r w))
        (superimpose C (((closedNeighborFinset G v).erase w).image r))}
  have hBadIn_pair : ∀ v : V, ∀ w ∈ closedNeighborFinset G v,
      (μ.toOuterMeasure (BadIn v w)).toReal ≤ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
    intro v w hw
    set U := (closedNeighborFinset G v).erase w
    have hUk : U.card ≤ Δ + 1 :=
      (Finset.card_erase_le).trans (card_closedNeighborFinset_le G hΔ v)
    have hwU : w ∉ U := Finset.notMem_erase w _
    -- Split `r : V → BitString aC` into `(r w, r|_{V \ {w}})`.
    let e : (V → BitString aC) ≃ BitString aC × ({u : V // u ≠ w} → BitString aC) :=
      { toFun := fun r ↦ (r w, fun u ↦ r u.1)
        invFun := fun q u ↦ if h : u = w then q.1 else q.2 ⟨u, h⟩
        left_inv := fun r ↦ by funext u; by_cases h : u = w <;> simp [h]
        right_inv := fun ⟨s, g⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext u
          simp [u.2] }
    have hcard_BadIn :
        (Finset.univ.filter fun r : V → BitString aC ↦ r ∈ BadIn v w).card ≤
          ∑ s : BitString aC,
            (Finset.univ.filter fun g : {u : V // u ≠ w} → BitString aC ↦
              Function.Injective (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              s ∉ Finset.univ.image (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              dIntersects (5 * (aC : ℝ)) (C s)
                (superimpose C (Finset.univ.image
                  (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩)))).card := by
      have h1 : (Finset.univ.filter fun r : V → BitString aC ↦ r ∈ BadIn v w).card ≤
          (Finset.univ.filter fun q : BitString aC × ({u : V // u ≠ w} → BitString aC) ↦
            Function.Injective (fun u : U ↦ q.2 ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
            q.1 ∉ Finset.univ.image (fun u : U ↦ q.2 ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
            dIntersects (5 * (aC : ℝ)) (C q.1)
              (superimpose C (Finset.univ.image
                (fun u : U ↦ q.2 ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩)))).card := by
        refine Finset.card_le_card_of_injOn e ?_ (fun _ _ _ _ h ↦ e.injective h)
        intro r hr
        rw [Finset.mem_coe, Finset.mem_filter] at hr
        have hr' : r ∈ BadIn v w := hr.2
        have himg : U.image r =
          Finset.univ.image (fun u : U ↦ (e r).2 ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) := by
          ext z
          simp [e]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩)
        · intro u₁ u₂ h
          exact Subtype.ext (hr'.1 h)
        · rw [← himg]
          intro hmem
          obtain ⟨u, hu, hru⟩ := Finset.mem_image.mp hmem
          exact hwU (hr'.1 hru ▸ hu)
        · rw [← himg]
          exact hr'.2
      refine h1.trans_eq ?_
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.card_filter]
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have htotal : (Fintype.card (V → BitString aC) : ℝ) =
        ((2 ^ aC : ℕ) : ℝ) * (Fintype.card ({u : V // u ≠ w} → BitString aC) : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Cslib.BitString.card]
      push_cast
      rfl
    rw [htotal]
    calc ((Finset.univ.filter fun r : V → BitString aC ↦ r ∈ BadIn v w).card : ℝ) /
            (((2 ^ aC : ℕ) : ℝ) * (Fintype.card ({u : V // u ≠ w} → BitString aC) : ℝ))
        ≤ (∑ s : BitString aC,
            ((Finset.univ.filter fun g : {u : V // u ≠ w} → BitString aC ↦
              Function.Injective (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              s ∉ Finset.univ.image (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              dIntersects (5 * (aC : ℝ)) (C s)
                (superimpose C (Finset.univ.image
                  (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩)))).card : ℝ)) /
            (((2 ^ aC : ℕ) : ℝ) * (Fintype.card ({u : V // u ≠ w} → BitString aC) : ℝ)) := by
          gcongr
          exact_mod_cast hcard_BadIn
      _ = ∑ s : BitString aC,
            (((Finset.univ.filter fun g : {u : V // u ≠ w} → BitString aC ↦
              Function.Injective (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              s ∉ Finset.univ.image (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
              dIntersects (5 * (aC : ℝ)) (C s)
                (superimpose C (Finset.univ.image
                  (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩)))).card : ℝ) /
              (Fintype.card ({u : V // u ≠ w} → BitString aC) : ℝ)) / ((2 ^ aC : ℕ) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [div_mul_eq_div_div, div_right_comm]
      _ ≤ ∑ _s : BitString aC, (2 * (2 : ℝ) ^ (-(2 * aC : ℤ))) / ((2 ^ aC : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun s _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
          let emb : U ↪ {u : V // u ≠ w} :=
            ⟨fun u ↦ ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩,
              fun _ _ h ↦ Subtype.ext (congrArg (fun x : {u : V // u ≠ w} ↦ x.1) h)⟩
          have hprob_g := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding
            (α := BitString aC) emb
          have hL := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal
            (α := {u : V // u ≠ w} → BitString aC)
            ((fun g u ↦ g (emb u)) ⁻¹' {f : U → BitString aC |
              Function.Injective f ∧ s ∉ Finset.univ.image f ∧
              dIntersects (5 * (aC : ℝ)) (C s) (superimpose C (Finset.univ.image f))})
          rw [← PMF.toOuterMeasure_map_apply, hprob_g] at hL
          have hgoal :
              (((Finset.univ.filter fun g : {u : V // u ≠ w} → BitString aC ↦
                Function.Injective (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
                s ∉ Finset.univ.image (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩) ∧
                dIntersects (5 * (aC : ℝ)) (C s)
                  (superimpose C (Finset.univ.image
                    (fun u : U ↦ g ⟨u.1, fun h ↦ hwU (h ▸ u.2)⟩)))).card : ℝ) /
                (Fintype.card ({u : V // u ≠ w} → BitString aC) : ℝ)) =
              ((Cslib.Probability.PMF.uniformOfFintype (U → BitString aC)).toOuterMeasure
                {f : U → BitString aC |
                  Function.Injective f ∧ s ∉ Finset.univ.image f ∧
                  dIntersects (5 * (aC : ℝ)) (C s)
                    (superimpose C (Finset.univ.image f))}).toReal := by
            rw [hL]
            congr 3
            ext g
            simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_ofPred_eq]
            rfl
          rw [hgoal]
          exact prob_badMaps_le C hC hδt hkM (by rwa [Fintype.card_coe]) s
      _ = 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul]
          have hpos : ((2 ^ aC : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
  have hBadIn :
      (μ.toOuterMeasure (⋃ v : V, ⋃ w ∈ closedNeighborFinset G v, BadIn v w)).toReal ≤
        2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
    let pairs : Finset (V × V) :=
      Finset.univ.filter fun p ↦ p.2 ∈ closedNeighborFinset G p.1
    have hunion : (⋃ v : V, ⋃ w ∈ closedNeighborFinset G v, BadIn v w) =
        ⋃ p ∈ pairs, BadIn p.1 p.2 := by
      ext r
      simp [pairs]
    rw [hunion]
    calc (μ.toOuterMeasure (⋃ p ∈ pairs, BadIn p.1 p.2)).toReal
        ≤ ∑ p ∈ pairs, (μ.toOuterMeasure (BadIn p.1 p.2)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ _
      _ ≤ ∑ _p ∈ pairs, 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) :=
          Finset.sum_le_sum fun p hp ↦ hBadIn_pair p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (pairs.card : ℝ) * (2 * (2 : ℝ) ^ (-(2 * aC : ℤ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n ^ 2 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(2 * aC : ℤ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : pairs.card ≤ n ^ 2 := by
            calc pairs.card ≤ (Finset.univ : Finset (V × V)).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = n ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
          exact_mod_cast hcard
      _ = 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
          push_cast; ring
  -- Combine all three failure events.
  have hcover : {r : V → BitString aC | ¬ GoodNotIntersect G C r} ⊆
      {r | ¬ Function.Injective r} ∪
        ((⋃ v : V, ⋃ s : BitString aC, BadOut v s) ∪
          (⋃ v : V, ⋃ w ∈ closedNeighborFinset G v, BadIn v w)) := by
    intro r hr
    by_cases hinj : Function.Injective r
    · right
      simp only [Set.mem_ofPred_eq, GoodNotIntersect, hinj, true_and, not_forall, not_not] at hr
      obtain ⟨v, s, hds⟩ := hr
      by_cases hs : s ∈ (closedNeighborFinset G v).image r
      · right
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
        have herase : ((closedNeighborFinset G v).image r).erase (r w) =
            ((closedNeighborFinset G v).erase w).image r := by
          rw [Finset.image_erase hinj]
        rw [herase] at hds
        exact Set.mem_iUnion.mpr ⟨v, Set.mem_biUnion hw ⟨hinj, hds⟩⟩
      · left
        rw [Finset.erase_eq_of_notMem hs] at hds
        exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨s, ⟨hinj, hs, hds⟩⟩⟩
    · exact Or.inl hinj
  have hfail_le : (μ.toOuterMeasure {r | ¬ GoodNotIntersect G C r}).toReal ≤
      (n : ℝ) ^ (3 - (cε * γ : ℤ)) := by
    have hu1 := ENNReal.toReal_le_add (MeasureTheory.measure_union_le
        (μ := μ.toOuterMeasure) {r | ¬ Function.Injective r}
        ((⋃ v, ⋃ s, BadOut v s) ∪ (⋃ v, ⋃ w ∈ closedNeighborFinset G v, BadIn v w)))
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hu2 := ENNReal.toReal_le_add (MeasureTheory.measure_union_le
        (μ := μ.toOuterMeasure) (⋃ v, ⋃ s, BadOut v s)
        (⋃ v, ⋃ w ∈ closedNeighborFinset G v, BadIn v w))
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono hcover)
    have h2a_le : (2 : ℝ) ^ (-(aC : ℤ)) ≤ (n : ℝ) ^ (-(cε * γ : ℤ)) := by
      have ha_eq : (-(aC : ℤ)) = -((cε * γ : ℕ) * ℓ : ℤ) := by simp only [aC]; push_cast; ring
      rw [ha_eq]
      exact two_zpow_neg_mul_le_nat_zpow hn hn_le_2ℓ
    have hn2_mul : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(aC : ℤ)) ≤ 1 := by
      have h1 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ aC := by
        have h2ℓ : 2 * ℓ ≤ aC := by
          have h4ℓ : 4 * ℓ ≤ cε * γ * ℓ := Nat.mul_le_mul_right ℓ hcg4
          omega
        have hnat : n ^ 2 ≤ 2 ^ aC := by
          calc n ^ 2 ≤ (2 ^ ℓ) ^ 2 := Nat.pow_le_pow_left hn_le_2ℓ 2
            _ = 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ aC := Nat.pow_le_pow_right (by omega) h2ℓ
        exact_mod_cast hnat
      have hz : (2 : ℝ) ^ (-(aC : ℤ)) = ((2 : ℝ) ^ aC)⁻¹ := by rw [zpow_neg]; norm_cast
      rw [hz, mul_inv_le_iff₀ (by positivity), one_mul]
      exact h1
    have h2a2 : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) ≤ (2 : ℝ) ^ (-(aC : ℤ)) := by
      have hsplit : (2 : ℝ) ^ (-(2 * aC : ℤ)) =
          (2 : ℝ) ^ (-(aC : ℤ)) * (2 : ℝ) ^ (-(aC : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      rw [hsplit, ← mul_assoc]
      calc ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(aC : ℤ))) * (2 : ℝ) ^ (-(aC : ℤ))
          ≤ 1 * (2 : ℝ) ^ (-(aC : ℤ)) := mul_le_mul_of_nonneg_right hn2_mul (by positivity)
        _ = (2 : ℝ) ^ (-(aC : ℤ)) := one_mul _
    have hch2 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        have hdiv := Nat.mul_div_le (n * (n - 1)) 2
        have hle : n * (n - 1) ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
        exact hdiv.trans hle
      have hR : 2 * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hpoly : (n : ℝ) ^ 2 / 2 + 2 * (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 := by
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcube : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hz_split : (n : ℝ) ^ (3 - (cε * γ : ℤ)) = (n : ℝ) ^ 3 * (n : ℝ) ^ (-(cε * γ : ℤ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [sub_eq_add_neg, zpow_add₀ hn0]
      norm_cast
    calc (μ.toOuterMeasure {r | ¬ GoodNotIntersect G C r}).toReal
        ≤ ((n.choose 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) +
            2 * (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) +
            2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
          have hmono' : (μ.toOuterMeasure {r | ¬ GoodNotIntersect G C r}).toReal ≤
              (μ.toOuterMeasure ({r | ¬ Function.Injective r} ∪
                ((⋃ v, ⋃ s, BadOut v s) ∪
                  (⋃ v, ⋃ w ∈ closedNeighborFinset G v, BadIn v w)))).toReal := hmono
          linarith
      _ ≤ ((n : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (-(aC : ℤ)) +
            2 * (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) +
            2 * (2 : ℝ) ^ (-(aC : ℤ)) := by
          have h1 : ((n.choose 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) ≤
              ((n : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (-(aC : ℤ)) :=
            mul_le_mul_of_nonneg_right hch2 (by positivity)
          have h2 : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * aC : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(aC : ℤ)) := by
            linarith [mul_le_mul_of_nonneg_left h2a2 (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
      _ = ((n : ℝ) ^ 2 / 2 + 2 * (n : ℝ) + 2) * (2 : ℝ) ^ (-(aC : ℤ)) := by ring
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-(cε * γ : ℤ)) :=
          mul_le_mul hpoly h2a_le (by positivity) (by positivity)
      _ = (n : ℝ) ^ (3 - (cε * γ : ℤ)) := hz_split.symm
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {r | GoodNotIntersect G C r}
  have hcomp_eq : {r : V → BitString aC | GoodNotIntersect G C r}ᶜ =
      {r | ¬ GoodNotIntersect G C r} := rfl
  rw [hcomp_eq] at hcompl
  linarith

end NotIntersect

/-! ### Lemma `lem:Rdecode` (`main.tex:317`) -/

section RDecode

/-- Joint distribution of Phase 1 random strings `r : V → BitString aC` and per-node Phase 1 BSC
noise `η1 : V → BitString bC`. -/
noncomputable def phase1JointPMF (V : Type*) [Fintype V] (aC bC : ℕ) (ε : I) :
    PMF ((V → BitString aC) × (V → BitString bC)) :=
  let _ : DecidableEq V := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFintype (V → BitString aC)).bind fun r ↦
    (Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε).map (r, ·)

theorem phase1JointPMF_apply (V : Type*) [Fintype V] [DecidableEq V] (aC bC : ℕ) (ε : I)
    (r : V → BitString aC) (η1 : V → BitString bC) :
    phase1JointPMF V aC bC ε (r, η1) =
      Cslib.Probability.PMF.uniformOfFintype (V → BitString aC) r *
        (Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε) η1 := by
  simp only [phase1JointPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single r]
  · rw [tsum_eq_single η1]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro η' hη'
      simp [Ne.symm hη']
  · intro r' hr'
    simp [Ne.symm hr']

private theorem bsc_phase1_in_err_le {aC bC cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (s x : BitString bC) (hs_wt : weight s = cε * aC)
    (hin : ∀ j, s j = true → x j = true) :
    ((bscNoise (ι := Fin bC) ε).toOuterMeasure {η : BitString bC |
      dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ)) s (bitNot (x + η))}).toReal ≤
        (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
  classical
  have h12 : 0 < 1 - 2 * (ε : ℝ) := by linarith
  have hc_div : 144 / (1 - 2 * (ε : ℝ)) ^ 2 ≤ (cε : ℝ) := le_cEpsThreshold_div hcε
  have hc_sq : 144 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos h12)] at hc_div
  let J := onesFinset s
  have hJ : J.card = cε * aC := (card_onesFinset s).trans hs_wt
  let emb : J ↪ Fin bC := Function.Embedding.subtype _
  have hsub : {η : BitString bC |
        dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ)) s (bitNot (x + η))} ⊆
      (fun η (j : J) ↦ η (emb j)) ⁻¹' {ζ : J → Bool |
        (∑ _j : J, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
            (if b = true then (1 : ℝ) else 0)) +
          (Fintype.card J : ℝ) * ((1 - 2 * (ε : ℝ)) / 4) ≤
            ∑ j : J, if ζ j = true then (1 : ℝ) else 0} := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dIntersects_iff, emb,
      Function.Embedding.coe_subtype] at hη ⊢
    have hwt : (weight (bitAnd s (bitNot (x + η))) : ℝ) =
        ∑ j : J, if η j.1 = true then (1 : ℝ) else 0 := by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ s j = true)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ s j = true),
          ((bitAnd s (bitNot (x + η)) j).toNat : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hsf : s j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
        simp [hsf]
      rw [hzero, add_zero, Finset.sum_coe_sort (s := J) (f :=
        fun j ↦ if η j = true then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsj : s j = true := (Finset.mem_filter.mp hj).2
      have hxj : x j = true := hin j hsj
      change ((s j && !(xor (x j) (η j))).toNat : ℝ) = _
      rw [hsj, hxj]
      cases η j <;> simp
    have hmean : ∑ _j : J, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
        (if b = true then (1 : ℝ) else 0) = (Fintype.card J : ℝ) * (ε : ℝ) := by
      have h1 : ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
          (if b = true then (1 : ℝ) else 0) = (ε : ℝ) := by
        rw [Fintype.sum_bool]
        simp [Cslib.Probability.PMF.coin_apply_toReal]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hwt, hmean, Fintype.card_coe, hJ]
    linarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (p := fun _ : J ↦ Cslib.Probability.PMF.coin ε)
    (score := fun _ b ↦ if b = true then (1 : ℝ) else 0)
    (fun _ b _ ↦ by cases b <;> simp) (γ := (1 - 2 * (ε : ℝ)) / 4) (by linarith)
  calc ((bscNoise (ι := Fin bC) ε).toOuterMeasure _).toReal
      ≤ ((bscNoise (ι := Fin bC) ε).toOuterMeasure ((fun η (j : J) ↦ η (emb j)) ⁻¹' _)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((bscNoise ε).toOuterMeasure.mono hsub)
    _ = (((bscNoise (ι := Fin bC) ε).map (fun η (j : J) ↦ η (emb j))).toOuterMeasure _).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
    _ ≤ Real.exp (-2 * (Fintype.card J : ℝ) * ((1 - 2 * (ε : ℝ)) / 4) ^ 2) := by
        rw [bscNoise_map_comp_embedding ε emb, bscNoise_eq_pi]
        exact hhoeff
    _ ≤ Real.exp (-(2 * (aC : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Fintype.card_coe, hJ, Nat.cast_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) aC]
    _ ≤ (2 : ℝ) ^ (-(2 * aC : ℤ)) := exp_neg_two_mul_le_two_zpow

private theorem bsc_phase1_out_err_le {aC bC cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (s x : BitString bC) (hs_wt : weight s = cε * aC)
    (hout : weight (bitAnd s x) < 5 * aC) :
    ((bscNoise (ι := Fin bC) ε).toOuterMeasure {η : BitString bC |
      ¬ dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ)) s (bitNot (x + η))}).toReal ≤
        (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
  classical
  have h12 : 0 < 1 - 2 * (ε : ℝ) := by linarith
  have hc_div : 144 / (1 - 2 * (ε : ℝ)) ^ 2 ≤ (cε : ℝ) := le_cEpsThreshold_div hcε
  have hc_sq : 144 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos h12)] at hc_div
  have hc108 : 108 ≤ cε := (le_max_left 108 _).trans hcε
  have hnot_ge : (cε - 5) * aC ≤ (onesFinset (bitAnd s (bitNot x))).card := by
    rw [card_onesFinset]
    have hadd := weight_bitAnd_add_bitNot s x
    rw [hs_wt] at hadd
    have hsub : (cε - 5) * aC = cε * aC - 5 * aC := Nat.sub_mul cε 5 aC
    omega
  obtain ⟨J₀, hJ₀_sub, hJ₀_card⟩ := Finset.exists_subset_card_eq hnot_ge
  let emb : J₀ ↪ Fin bC := Function.Embedding.subtype _
  have hsub : {η : BitString bC |
        ¬ dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ)) s (bitNot (x + η))} ⊆
      (fun η (j : J₀) ↦ η (emb j)) ⁻¹' {ζ : J₀ → Bool |
        (∑ _j : J₀, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
            (if b = true then (1 : ℝ) else 0)) +
          (Fintype.card J₀ : ℝ) * ((1 - 2 * (ε : ℝ)) / 2) ≤
            ∑ j : J₀, if ζ j = true then (1 : ℝ) else 0} := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dIntersects_iff, not_le, emb,
      Function.Embedding.coe_subtype] at hη ⊢
    have hwt_ge : ((J₀.card : ℝ) - ∑ j : J₀, if η j.1 = true then (1 : ℝ) else 0) ≤
        (weight (bitAnd s (bitNot (x + η))) : ℝ) := by
      have h1 : (J₀.filter fun j ↦ η j = false).card ≤ weight (bitAnd s (bitNot (x + η))) := by
        rw [← card_onesFinset]
        refine Finset.card_le_card fun j hj ↦ ?_
        have hj' := Finset.mem_filter.mp hj
        have hmem := mem_onesFinset.mp (hJ₀_sub hj'.1)
        rw [bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at hmem
        rw [mem_onesFinset]
        change (s j && !(xor (x j) (η j))) = true
        rw [hmem.1, hmem.2, hj'.2]
        rfl
      have h2 : (J₀.filter fun j ↦ η j = false).card + (J₀.filter fun j ↦ η j = true).card =
          J₀.card := by
        have hdisj : Disjoint (J₀.filter fun j ↦ η j = false) (J₀.filter fun j ↦ η j = true) :=
          Finset.disjoint_filter.mpr fun _ _ hf ht ↦ Bool.false_ne_true (hf.symm.trans ht)
        have hunion : (J₀.filter fun j ↦ η j = false) ∪ (J₀.filter fun j ↦ η j = true) = J₀ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter]
          cases η j <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h3 : ((J₀.filter fun j ↦ η j = true).card : ℝ) =
          ∑ j : J₀, if η j.1 = true then (1 : ℝ) else 0 := by
        rw [Finset.sum_coe_sort (s := J₀) (f := fun j ↦ if η j = true then (1 : ℝ) else 0),
          Finset.sum_boole]
      have h1R : ((J₀.filter fun j ↦ η j = false).card : ℝ) ≤
          (weight (bitAnd s (bitNot (x + η))) : ℝ) := Nat.cast_le.mpr h1
      have h2R : ((J₀.filter fun j ↦ η j = false).card : ℝ) +
          ((J₀.filter fun j ↦ η j = true).card : ℝ) = (J₀.card : ℝ) := by exact_mod_cast h2
      linarith
    have hmean : ∑ _j : J₀, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
        (if b = true then (1 : ℝ) else 0) = (Fintype.card J₀ : ℝ) * (ε : ℝ) := by
      have h1 : ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal *
          (if b = true then (1 : ℝ) else 0) = (ε : ℝ) := by
        rw [Fintype.sum_bool]
        simp [Cslib.Probability.PMF.coin_apply_toReal]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hmean, Fintype.card_coe, hJ₀_card]
    rw [hJ₀_card] at hwt_ge
    have hsub_cast : (((cε - 5) * aC : ℕ) : ℝ) = ((cε : ℝ) - 5) * (aC : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    have hmul_cast : ((cε * aC : ℕ) : ℝ) = (cε : ℝ) * (aC : ℝ) := Nat.cast_mul cε aC
    rw [hsub_cast] at hwt_ge ⊢
    rw [hmul_cast] at hη
    have h12_le1 : 1 - 2 * (ε : ℝ) ≤ 1 := by linarith [ε.2.1]
    have hc20 : 20 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) := by
      have hsq_le : (1 - 2 * (ε : ℝ)) ^ 2 ≤ 1 - 2 * (ε : ℝ) := by nlinarith
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) aC]
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (p := fun _ : J₀ ↦ Cslib.Probability.PMF.coin ε)
    (score := fun _ b ↦ if b = true then (1 : ℝ) else 0)
    (fun _ b _ ↦ by cases b <;> simp) (γ := (1 - 2 * (ε : ℝ)) / 2) (by linarith)
  calc ((bscNoise (ι := Fin bC) ε).toOuterMeasure _).toReal
      ≤ ((bscNoise (ι := Fin bC) ε).toOuterMeasure ((fun η (j : J₀) ↦ η (emb j)) ⁻¹' _)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((bscNoise ε).toOuterMeasure.mono hsub)
    _ = (((bscNoise (ι :=
      Fin bC) ε).map (fun η (j : J₀) ↦ η (emb j))).toOuterMeasure _).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
    _ ≤ Real.exp (-2 * (Fintype.card J₀ : ℝ) * ((1 - 2 * (ε : ℝ)) / 2) ^ 2) := by
        rw [bscNoise_map_comp_embedding ε emb, bscNoise_eq_pi]
        exact hhoeff
    _ ≤ Real.exp (-(2 * (aC : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Fintype.card_coe, hJ₀_card, Nat.cast_mul, Nat.cast_sub (by omega)]
        have h12_le1 : 1 - 2 * (ε : ℝ) ≤ 1 := by linarith [ε.2.1]
        have hsq_le1 : (1 - 2 * (ε : ℝ)) ^ 2 ≤ 1 := by nlinarith
        have h4 : 4 ≤ ((cε : ℝ) - 5) * (1 - 2 * (ε : ℝ)) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) aC]
    _ ≤ (2 : ℝ) ^ (-(2 * aC : ℤ)) := exp_neg_two_mul_le_two_zpow

/-- Conditioned on `GoodNotIntersect G C r`, Phase 1 decodes `R~_v = R_v` for every node `v` with
noise-failure probability at most `n ^ (1 - c_ε γ)`. -/
theorem phase1_noise_fail_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ γ cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hn : 1 ≤ Fintype.card V) (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (C : BitString (cε * γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hC : IsBeepCode (cε * γ * Nat.clog 2 (Fintype.card V)) (Δ + 1) (1 / (cε : ℝ))
      (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) C)
    (r : V → BitString (cε * γ * Nat.clog 2 (Fintype.card V)))
    (hr : GoodNotIntersect G C r) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦
        bscNoise (ι := Fin (cε ^ 2 * (Δ +
          1) * (cε * γ * Nat.clog 2 (Fintype.card V)))) ε).toOuterMeasure
      {η1 | ¬ ∀ v : V,
        phase1Decode C (ε : ℝ) (cε * (cε * γ * Nat.clog 2 (Fintype.card V)))
          (phase1Noiseless G C r v + η1 v) = (closedNeighborFinset G v).image r}).toReal ≤
        (Fintype.card V : ℝ) ^ (1 - (cε * γ : ℤ)) := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let aC := cε * γ * ℓ
  let bC := cε ^ 2 * (Δ + 1) * aC
  let μN := Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε
  have hcε_pos : 0 < cε := lt_of_lt_of_le (cEpsThreshold_pos _) hcε
  have hwt : ∀ s : BitString aC, weight (C s) = cε * aC := by
    intro s
    have h1 := hC.weight_eq s
    have h2 : (1 / (cε : ℝ)) * (bC : ℝ) / ((Δ + 1 : ℕ) : ℝ) = ((cε * aC : ℕ) : ℝ) := by
      have hc0 : (cε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcε_pos.ne'
      have hk0 : ((Δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [bC, Nat.cast_mul, Nat.cast_pow]
      field_simp
    rw [h2] at h1
    exact_mod_cast h1
  let Bad (v : V) (s : BitString aC) : Set (V → BitString bC) :=
    {η1 | (s ∈ phase1Decode C (ε : ℝ) (cε * aC) (phase1Noiseless G C r v + η1 v)) ↔
      s ∉ (closedNeighborFinset G v).image r}
  have hsub : {η1 | ¬ ∀ v : V,
        phase1Decode C (ε : ℝ) (cε * aC) (phase1Noiseless G C r v + η1 v) =
          (closedNeighborFinset G v).image r} ⊆
      ⋃ p ∈ (Finset.univ : Finset (V × BitString aC)), Bad p.1 p.2 := by
    intro η1 hη1
    simp only [Set.mem_ofPred_eq, not_forall] at hη1
    obtain ⟨v, hv⟩ := hη1
    have hex : ∃ s : BitString aC,
        (s ∈ phase1Decode C (ε : ℝ) (cε * aC) (phase1Noiseless G C r v + η1 v)) ≠
          (s ∈ (closedNeighborFinset G v).image r) := by
      by_contra h
      push Not at h
      exact hv (Finset.ext fun s ↦ by rw [h s])
    obtain ⟨s, hs⟩ := hex
    refine Set.mem_biUnion (Finset.mem_univ (v, s)) ?_
    simp only [Bad, Set.mem_ofPred_eq]
    by_cases hm : s ∈ (closedNeighborFinset G v).image r <;> simp_all
  calc (μN.toOuterMeasure _).toReal
      ≤ (μN.toOuterMeasure (⋃ p ∈ (Finset.univ : Finset (V × BitString aC)),
          Bad p.1 p.2)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μN.toOuterMeasure.mono hsub)
    _ ≤ ∑ p : V × BitString aC, (μN.toOuterMeasure (Bad p.1 p.2)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μN _ _
    _ ≤ ∑ _p : V × BitString aC, (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
        refine Finset.sum_le_sum fun ⟨v, s⟩ _ ↦ ?_
        have heval : μN.map (fun η1 ↦ η1 v) = bscNoise (ι := Fin bC) ε :=
          Cslib.Probability.PMF.pi_map_eval _ v
        by_cases hmem : s ∈ (closedNeighborFinset G v).image r
        · have hin : ∀ j, C s j = true → phase1Noiseless G C r v j = true := by
            intro j hj
            exact (superimpose_apply_eq_true _ _ _).mpr ⟨s, hmem, hj⟩
          have hpre : Bad v s = (fun η1 : V → BitString bC ↦ η1 v) ⁻¹'
              {η | dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ))
                (C s) (bitNot (phase1Noiseless G C r v + η))} := by
            ext η1
            simp only [Bad, Set.mem_preimage, Set.mem_ofPred_eq, hmem, not_true_eq_false,
              iff_false, phase1Decode, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hpre, ← PMF.toOuterMeasure_map_apply, heval]
          exact bsc_phase1_in_err_le hε hcε (C s) (phase1Noiseless G C r v) (hwt s) hin
        · have hout : weight (bitAnd (C s) (phase1Noiseless G C r v)) < 5 * aC := by
            have hni := hr.2 v s
            rw [Finset.erase_eq_of_notMem hmem] at hni
            simp only [dIntersects_iff, not_le] at hni
            exact_mod_cast hni
          have hpre : Bad v s = (fun η1 : V → BitString bC ↦ η1 v) ⁻¹'
              {η | ¬ dIntersects ((2 * (ε : ℝ) + 1) / 4 * ((cε * aC : ℕ) : ℝ))
                (C s) (bitNot (phase1Noiseless G C r v + η))} := by
            ext η1
            simp only [Bad, Set.mem_preimage, Set.mem_ofPred_eq, hmem, not_false_eq_true,
              iff_true, phase1Decode, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hpre, ← PMF.toOuterMeasure_map_apply, heval]
          exact bsc_phase1_out_err_le hε hcε (C s) (phase1Noiseless G C r v) (hwt s) hout
    _ = (n : ℝ) * (2 : ℝ) ^ (-(aC : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Cslib.BitString.card,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
        congr 1
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
    _ ≤ (n : ℝ) ^ (1 - (cε * γ : ℤ)) := by
        have h2a_le : (2 : ℝ) ^ (-(aC : ℤ)) ≤ (n : ℝ) ^ (-(cε * γ : ℤ)) := by
          have ha_eq : (-(aC : ℤ)) = -((cε * γ : ℕ) * ℓ : ℤ) := by simp only [aC]; push_cast; ring
          rw [ha_eq]
          exact two_zpow_neg_mul_le_nat_zpow hn (Nat.le_pow_clog (by omega) n)
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hz : (n : ℝ) ^ (1 - (cε * γ : ℤ)) = (n : ℝ) * (n : ℝ) ^ (-(cε * γ : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ hn0, zpow_one]
        rw [hz]
        exact mul_le_mul_of_nonneg_left h2a_le (Nat.cast_nonneg n)

/-- **Lemma `lem:Rdecode`** (`main.tex:317`): for `cε ≥ cEpsThreshold ε`, with probability at least
`1 - n^(4 - c_ε γ)`, every node `v` correctly decodes `R~_v = R_v` (and `GoodNotIntersect G C r`
holds). -/
theorem lem_Rdecode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ γ cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hn : 1 ≤ Fintype.card V) (hΔn : Δ + 1 ≤ Fintype.card V)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (C : BitString (cε * γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hC : IsBeepCode (cε * γ * Nat.clog 2 (Fintype.card V)) (Δ + 1) (1 / (cε : ℝ))
      (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) C) :
    1 - (Fintype.card V : ℝ) ^ (4 - (cε * γ : ℤ)) ≤
      ((phase1JointPMF V (cε * γ * Nat.clog 2 (Fintype.card V))
          (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) ε).toOuterMeasure
        {p | GoodNotIntersect G C p.1 ∧ ∀ v : V,
          phase1Decode C (ε : ℝ) (cε * (cε * γ * Nat.clog 2 (Fintype.card V)))
            (phase1Noiseless G C p.1 v + p.2 v) =
              (closedNeighborFinset G v).image p.1}).toReal := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let aC := cε * γ * ℓ
  let bC := cε ^ 2 * (Δ + 1) * aC
  have hcε_pos : 0 < cε := lt_of_lt_of_le (cEpsThreshold_pos _) hcε
  by_cases hn1 : n = 1
  · have h0 : 1 - (n : ℝ) ^ (4 - (cε * γ : ℤ)) = 0 := by rw [hn1, Nat.cast_one, one_zpow, sub_self]
    rw [h0]
    exact ENNReal.toReal_nonneg
  have hn2 : 2 ≤ n := by omega
  let μR := Cslib.Probability.PMF.uniformOfFintype (V → BitString aC)
  let μN := Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε
  let E : Set ((V → BitString aC) × (V → BitString bC)) :=
    {p | GoodNotIntersect G C p.1 ∧ ∀ v : V,
      phase1Decode C (ε : ℝ) (cε * aC) (phase1Noiseless G C p.1 v + p.2 v) =
        (closedNeighborFinset G v).image p.1}
  have hfail : ((phase1JointPMF V aC bC ε).toOuterMeasure Eᶜ).toReal ≤
      (n : ℝ) ^ (4 - (cε * γ : ℤ)) := by
    have hbind : ((phase1JointPMF V aC bC ε).toOuterMeasure Eᶜ).toReal =
        ∑ r : V → BitString aC, (μR r).toReal *
          (μN.toOuterMeasure {η1 | (r, η1) ∈ Eᶜ}).toReal := by
      rw [phase1JointPMF, PMF.toOuterMeasure_bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun r _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
      congr 2
      convert rfl
    rw [hbind]
    have hsplit : ∑ r : V → BitString aC, (μR r).toReal *
          (μN.toOuterMeasure {η1 | (r, η1) ∈ Eᶜ}).toReal ≤
        (μR.toOuterMeasure {r | ¬ GoodNotIntersect G C r}).toReal +
          (n : ℝ) ^ (1 - (cε * γ : ℤ)) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hsum1 : ∑ r : V → BitString aC, (μR r).toReal * (n : ℝ) ^ (1 - (cε * γ : ℤ)) =
          (n : ℝ) ^ (1 - (cε * γ : ℤ)) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μR, one_mul]
      rw [← hsum1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases hr : GoodNotIntersect G C r
      · simp only [Set.mem_ofPred_eq, hr, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hset : {η1 : V → BitString bC | (r, η1) ∈ Eᶜ} =
            {η1 | ¬ ∀ v : V, phase1Decode C (ε : ℝ) (cε * aC)
              (phase1Noiseless G C r v + η1 v) = (closedNeighborFinset G v).image r} := by
          ext η1
          simp [E, hr]
        rw [hset]
        exact phase1_noise_fail_prob_le G hε hn hcε C hC r hr
      · simp only [Set.mem_ofPred_eq, hr, not_false_eq_true, ↓reduceIte, mul_one]
        have hle1 : (μN.toOuterMeasure {η1 | (r, η1) ∈ Eᶜ}).toReal ≤ 1 := by
          have := Cslib.Probability.PMF.toOuterMeasure_le_one μN {η1 | (r, η1) ∈ Eᶜ}
          exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
        have h1 : (μR r).toReal * (μN.toOuterMeasure {η1 | (r, η1) ∈ Eᶜ}).toReal ≤
            (μR r).toReal := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
        have h2 : 0 ≤ (μR r).toReal * (n : ℝ) ^ (1 - (cε * γ : ℤ)) := by
          exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
        linarith
    have hnotint := lem_notintersect G hΔ hn hΔn hcε_pos C hC
    have hcomplR := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μR
      {r | GoodNotIntersect G C r}
    have hni_fail : (μR.toOuterMeasure {r | ¬ GoodNotIntersect G C r}).toReal ≤
        (n : ℝ) ^ (3 - (cε * γ : ℤ)) := by
      have hce : {r : V → BitString aC | GoodNotIntersect G C r}ᶜ =
          {r | ¬ GoodNotIntersect G C r} := rfl
      rw [hce] at hcomplR
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hpow_sum : (n : ℝ) ^ (3 - (cε * γ : ℤ)) + (n : ℝ) ^ (1 - (cε * γ : ℤ)) ≤
        (n : ℝ) ^ (4 - (cε * γ : ℤ)) := by
      have h3 : (n : ℝ) ^ (3 - (cε * γ : ℤ)) = (n : ℝ) ^ 3 * (n : ℝ) ^ (-(cε * γ : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hn0]; norm_cast
      have h1 : (n : ℝ) ^ (1 - (cε * γ : ℤ)) = (n : ℝ) * (n : ℝ) ^ (-(cε * γ : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hn0, zpow_one]
      have h4 : (n : ℝ) ^ (4 - (cε * γ : ℤ)) = (n : ℝ) ^ 4 * (n : ℝ) ^ (-(cε * γ : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hn0]; norm_cast
      rw [h3, h1, h4, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcube : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      have hfour : 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith
      nlinarith
    linarith
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (phase1JointPMF V aC bC ε) E
  linarith

end RDecode

end Papers.arxiv_2303_15346
