module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.InfoTheory
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section 5 Hard Distribution, Direct-Sum Superadditivity, and Zero-Communication Bounds

Provides the core probabilistic and information-theoretic building blocks for the lower bound of
**Theorem 3** in Section 5 of Oshman and Roth (ICALP 2023, DOI `10.4230/LIPIcs.ICALP.2023.95`):

* `hardDist`: the i.i.d. `Bern(p)` product distribution over `({0,1}^n)^k` with `p = (s / n)^(1/k)`,
  together with exact expected intersection size (`hardDist_expectedIntersectionSize`) and
  intersection entropy bounds (`hardDist_intersectionEntropy_bounds`).
* `sum_mutualInfo_blockProj_le`: direct-sum superadditivity of mutual information across disjoint
  blocks of coordinates under `hardDist`, proved via **Lemma 5**
  (`lemma5_condMutualInfo_of_indep`).
* `prob_weakBlockEvent_inter_flag_le`, `weakBlockEvent_prefix_contradiction`, and
  `zeroComm_weak_prob_le`: weak-output model upper bounds when players make independent local
  decisions without additional communication.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability Cslib.Probability.PMF
open scoped unitInterval

/-! ### Hard product distribution `hardDist` and intersection statistics -/

/-- The i.i.d. hard product distribution for Theorem 3: every bit `X^ℓ_i` across all `k` players
and `n` coordinates is drawn independently from `Bern(p)`. -/
noncomputable def hardDist (n k : ℕ) (p : I) : ProductDist n k :=
  fun _ ↦ pi (fun _ : Fin n ↦ coin p)

theorem hardDist_apply (n k : ℕ) (p : I) (ℓ : Fin k) :
    hardDist n k p ℓ = pi (fun _ : Fin n ↦ coin p) := by rfl

theorem hardDist_marginal (n k : ℕ) (p : I) (ℓ : Fin k) (i : Fin n) :
    marginal (hardDist n k p) ℓ i = (p : ℝ) := by
  rw [marginal_eq, hardDist_apply, pi_map_eval, coin_apply_toReal]
  simp

theorem hardDist_expectedIntersectionBit (n k : ℕ) (p : I) (i : Fin n) :
    expectedIntersectionBit (hardDist n k p).toPMF i = (p : ℝ) ^ k := by
  rw [expectedIntersectionBit_product]
  simp [hardDist_marginal]

theorem hardDist_expectedIntersectionSize (n k : ℕ) (p : I) :
    expectedIntersectionSize (hardDist n k p).toPMF = (n : ℝ) * (p : ℝ) ^ k := by
  rw [expectedIntersectionSize_eq_sum]
  simp [hardDist_expectedIntersectionBit]

/-- Under `hardDist n k p`, the intersection vector `S ∈ {0,1}^n` is distributed as `n` i.i.d.
`Bern(p^k)` bits. -/
theorem hardDist_map_intersection (n k : ℕ) (p : I) :
    (hardDist n k p).toPMF.map intersection =
      pi (fun _ : Fin n ↦ coin ⟨(p : ℝ) ^ k, pow_nonneg p.2.1 k, pow_le_one₀ p.2.1 p.2.2⟩) := by
  let q : I := ⟨(p : ℝ) ^ k, pow_nonneg p.2.1 k, pow_le_one₀ p.2.1 p.2.2⟩
  -- Swap `Fin k → Fin n → Bool` with `Fin n → Fin k → Bool` to apply `pi_map`.
  let swap : Input n k → (Fin n → Fin k → Bool) := fun X i ↦ fun ℓ ↦ X ℓ i
  let swapInv : (Fin n → Fin k → Bool) → Input n k := fun Y ℓ i ↦ Y i ℓ
  let eSwap : Input n k ≃ (Fin n → Fin k → Bool) :=
    { toFun := swap, invFun := swapInv, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hswap_dist :
      (hardDist n k p).toPMF.map swap =
        pi (fun _ : Fin n ↦ pi (fun _ : Fin k ↦ coin p)) := by
    ext Y
    change ((hardDist n k p).toPMF.map eSwap) Y = _
    rw [PMF.map_apply, tsum_eq_single (eSwap.symm Y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, ProductDist.toPMF_eq_pi, hardDist, pi_apply]
      rw [Finset.prod_comm]
      rfl
    · intro X hX
      have hne : Y ≠ eSwap X := fun h ↦ hX (by rw [h]; exact eSwap.symm_apply_apply X)
      simp [hne]
  have hbit_law :
      (pi (fun _ : Fin k ↦ coin p)).map (fun v : Fin k → Bool ↦ decide (∀ ℓ : Fin k, v ℓ = true)) =
        coin q := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have htrue :
        (((pi (fun _ : Fin k ↦ coin p)).map
            (fun v : Fin k → Bool ↦ decide (∀ ℓ : Fin k, v ℓ = true))) true).toReal =
          (p : ℝ) ^ k := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun _ : Fin k ↦ true)]
      · simp [pi_apply, coin_apply_toReal]
      · intro v _ hv
        have hnot : ¬ ∀ ℓ : Fin k, v ℓ = true := fun h ↦ hv (funext h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    cases b
    · rw [toReal_false_eq_one_sub, htrue, coin_apply_toReal]
      simp [q]
    · rw [htrue, coin_apply_toReal]
      simp [q]
  have hcomp : intersection =
      (fun (Y : Fin n → Fin k → Bool) (i : Fin n) ↦ decide (∀ ℓ : Fin k, Y i ℓ = true)) ∘ swap := by
    funext X i
    simp [intersection_apply, intersectionBit_eq_decide, swap]
  rw [hcomp, ← PMF.map_comp, hswap_dist]
  exact (pi_map (fun _ : Fin n ↦ pi (fun _ : Fin k ↦ coin p))
    (fun _ v ↦ decide (∀ ℓ : Fin k, v ℓ = true))).symm.trans (by
      congr 1; funext _; exact hbit_law)

/-- Entropy of `n` i.i.d. copies of a finite distribution `q` equals `n * entropy q`. -/
theorem entropy_pi_const {α : Type*} [Finite α] (n : ℕ) (q : PMF α) :
    entropy (pi (fun _ : Fin n ↦ q)) = (n : ℝ) * entropy q := by
  let _ : Fintype α := Fintype.ofFinite α
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact entropy_eq_zero_of_subsingleton_support _ (Set.subsingleton_of_subsingleton)
  | succ m ih =>
    rw [pi_fin_succ m q]
    have hpair :
        (q.bind fun first ↦ (pi fun _ : Fin m ↦ q).map (Fin.cons first)) =
          (q.bind fun first ↦ (pi fun _ : Fin m ↦ q).map (first, ·)).map
            (fun p ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2) := by
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hpair, entropy_map_of_injective _ (by
      intro a b h
      have h0 := congrFun h 0
      simp only [Fin.cons_zero] at h0
      have ht : a.2 = b.2 := funext fun i ↦ by
        have hi := congrFun h i.succ
        simpa using hi
      exact Prod.ext h0 ht), entropy_prod, ih]
    push_cast
    ring

theorem hardDist_intersectionEntropy_eq (n k : ℕ) (p : I) :
    intersectionEntropy (hardDist n k p).toPMF = (n : ℝ) * binaryEntropyBits ((p : ℝ) ^ k) := by
  rw [intersectionEntropy_eq, hardDist_map_intersection, entropy_pi_const,
    entropy_coin_eq_binaryEntropyBits]

/-- Entropy bounds for Theorem 3 (Bullet 2): when `2 ≤ k ≤ log₂ n`, `1 ≤ s ≤ n / 2`, and
`p^k = s / n`, the intersection entropy satisfies `s ≤ H(S) ≤ (s + 1) * log₂ n`. -/
theorem hardDist_intersectionEntropy_bounds {n k : ℕ} {s : ℝ} {p : I}
    (hk : 2 ≤ k) (hk_log : (k : ℝ) ≤ Real.logb 2 n)
    (hs1 : 1 ≤ s) (hs2 : s ≤ (n : ℝ) / 2)
    (hpk : (p : ℝ) ^ k = s / (n : ℝ)) :
    s ≤ intersectionEntropy (hardDist n k p).toPMF ∧
      intersectionEntropy (hardDist n k p).toPMF ≤ (s + 1) * Real.logb 2 n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 n := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hq_pos : 0 < s / (n : ℝ) := div_pos (by linarith) hn_pos
  have hq_le_half : s / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]
    linarith
  have hq_lt1 : s / (n : ℝ) < 1 := by linarith
  rw [hardDist_intersectionEntropy_eq, hpk]
  constructor
  · have hmin := min_le_binaryEntropyBits ⟨hq_pos.le, hq_lt1.le⟩
    have hmin_eq : min (s / (n : ℝ)) (1 - s / (n : ℝ)) = s / (n : ℝ) :=
      min_eq_left (by linarith)
    rw [hmin_eq] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin hn_pos.le
    rwa [mul_div_cancel₀ s hn_pos.ne'] at hmul
  · -- Upper bound: `n * H(s/n) = s * log₂(n/s) + n*(1 - s/n) * log₂(1/(1 - s/n)) ≤ (s + 1) log₂ n`.
    set q : ℝ := s / (n : ℝ)
    have h1q_pos : 0 < 1 - q := by linarith
    have hterm1 : (n : ℝ) * Real.negMulLog q = s * (Real.log n - Real.log s) := by
      rw [Real.negMulLog, Real.log_div (by linarith : s ≠ 0) hn_pos.ne']
      have hnq : (n : ℝ) * q = s := mul_div_cancel₀ s hn_pos.ne'
      calc
        (n : ℝ) * (-q * (Real.log s - Real.log n))
            = ((n : ℝ) * q) * (Real.log n - Real.log s) := by ring
        _ = s * (Real.log n - Real.log s) := by rw [hnq]
    have hterm2 : (n : ℝ) * Real.negMulLog (1 - q) ≤ s := by
      have hexp : 1 / (1 - q) ≤ Real.exp (q / (1 - q)) := by
        have h := Real.add_one_le_exp (q / (1 - q))
        have heq : q / (1 - q) + 1 = 1 / (1 - q) := by
          field_simp [h1q_pos.ne']
          ring
        linarith
      have hlog : -Real.log (1 - q) ≤ q / (1 - q) := by
        have h := Real.log_le_log (one_div_pos.mpr h1q_pos) hexp
        rwa [Real.log_div one_ne_zero h1q_pos.ne', Real.log_one, zero_sub, Real.log_exp] at h
      have hneg : Real.negMulLog (1 - q) ≤ q := by
        rw [Real.negMulLog]
        have hmul := mul_le_mul_of_nonneg_left hlog h1q_pos.le
        rw [mul_div_cancel₀ q h1q_pos.ne'] at hmul
        linarith
      calc
        (n : ℝ) * Real.negMulLog (1 - q) ≤ (n : ℝ) * q :=
          mul_le_mul_of_nonneg_left hneg hn_pos.le
        _ = s := mul_div_cancel₀ s hn_pos.ne'
    have hs_extra : s * (1 - Real.log s) ≤ 1 := by
      have hs_pos : 0 < s := by linarith
      have hexp := Real.add_one_le_exp (1 / s - 1)
      have h1 : 1 / s ≤ Real.exp (1 / s - 1) := by linarith
      have hlog := Real.log_le_log (one_div_pos.mpr hs_pos) h1
      rw [Real.log_div one_ne_zero hs_pos.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
      have h2 : 1 - Real.log s ≤ 1 / s := by linarith
      calc
        s * (1 - Real.log s) ≤ s * (1 / s) := mul_le_mul_of_nonneg_left h2 hs_pos.le
        _ = 1 := mul_one_div_cancel hs_pos.ne'
    have h1_div_log2 : 1 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2]
      linarith [Real.log_two_gt_d9]
    have hbin_eq :
        binaryEntropyBits q = (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2 := by
      rw [← entropy_coin_eq_binaryEntropyBits ⟨q, hq_pos.le, hq_lt1.le⟩, entropy_eq_sum,
        Fintype.sum_bool]
      simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
    rw [hbin_eq, mul_div_assoc', mul_add, hterm1]
    have hnum : s * (Real.log n - Real.log s) + (n : ℝ) * Real.negMulLog (1 - q) ≤
        s * Real.log n + 1 := by
      linarith [hterm2, hs_extra]
    have hdiv := div_le_div_of_nonneg_right hnum hlog2.le
    have hrhs : (s * Real.log n + 1) / Real.log 2 = s * Real.logb 2 n + 1 / Real.log 2 := by
      rw [add_div, mul_div_assoc]; rfl
    linarith [hdiv, hrhs, h1_div_log2, hlog_ge2]

/-! ### Disjoint-coordinate factorization and direct-sum superadditivity -/

/-- Coordinate-subset projection of an `n`-bit `k`-player input onto `a` coordinates via `f`. -/
@[expose] def projCoords {n k a : ℕ} (f : Fin a → Fin n) (X : Input n k) : Input a k :=
  fun ℓ i ↦ X ℓ (f i)

/-- Under a single-player i.i.d. distribution `pi (fun _ : Fin n ↦ coin p)`, restricting to two
disjoint injective coordinate families `f : Fin a → Fin n` and `g : Fin b → Fin n` yields
independent i.i.d. vectors. -/
private theorem pi_coin_map_disjoint_pair {n a b : ℕ} (p : I)
    (f : Fin a → Fin n) (g : Fin b → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j, f i ≠ g j) :
    (pi (fun _ : Fin n ↦ coin p)).map (fun x ↦ (fun i ↦ x (f i), fun j ↦ x (g j))) =
      (pi (fun _ : Fin a ↦ coin p)).bind fun u ↦ (pi (fun _ : Fin b ↦ coin p)).map (u, ·) := by
  let Sf : Finset (Fin n) := Finset.univ.image f
  let Sg : Finset (Fin n) := Finset.univ.image g
  let Sfg : Finset (Fin n) := Sf ∪ Sg
  let Srest : Finset (Fin n) := Finset.univ \ Sfg
  have hSf_Sg : Disjoint Sf Sg := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hdisj i j
  have hSfg_rest : Disjoint Sfg Srest := disjoint_sdiff_self_right
  have hunion : Sfg ∪ Srest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  ext ⟨u, v⟩
  rw [PMF.map_apply, PMF.bind_apply]
  have hRHS :
      (∑' u' : Fin a → Bool, (pi (fun _ : Fin a ↦ coin p)) u' *
          ((pi (fun _ : Fin b ↦ coin p)).map (u', ·)) (u, v)) =
        (pi (fun _ : Fin a ↦ coin p)) u * (pi (fun _ : Fin b ↦ coin p)) v := by
    rw [tsum_eq_single u]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single v]
      · simp
      · intro v' hv'; simp [hv'.symm]
    · intro u' hu'
      have hz : ((pi (fun _ : Fin b ↦ coin p)).map (u', ·)) (u, v) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro v'
        have : (u, v) ≠ (u', v') := fun h ↦ hu' (congrArg Prod.fst h).symm
        simp [this]
      simp [hz]
  rw [hRHS, tsum_fintype]
  -- Parameterize `x : Fin n → Bool` matching `(u, v)` by its restriction `w : Srest → Bool`.
  let mkVec (w : Srest → Bool) : Fin n → Bool := fun t ↦
    if h1 : ∃ i, f i = t then u h1.choose
    else if h2 : ∃ j, g j = t then v h2.choose
    else if h3 : t ∈ Srest then w ⟨t, h3⟩
    else false
  have hmk_f : ∀ w i, mkVec w (f i) = u i := by
    intro w i
    have h1 : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp only [mkVec, h1, ↓reduceDIte]
    exact congrArg u (hf h1.choose_spec)
  have hmk_g : ∀ w j, mkVec w (g j) = v j := by
    intro w j
    have h1 : ¬ ∃ i, f i = g j := fun ⟨i, hi⟩ ↦ hdisj i j hi
    have h2 : ∃ j', g j' = g j := ⟨j, rfl⟩
    simp only [mkVec, h1, h2, ↓reduceDIte]
    exact congrArg v (hg h2.choose_spec)
  have hmk_rest : ∀ w (t : Srest), mkVec w t.1 = w t := by
    intro w t
    have ht_not : t.1 ∉ Sfg := (Finset.mem_sdiff.mp t.2).2
    have h1 : ¬ ∃ i, f i = t.1 := fun ⟨i, hi⟩ ↦
      ht_not (Finset.mem_union_left Sg (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
    have h2 : ¬ ∃ j, g j = t.1 := fun ⟨j, hj⟩ ↦
      ht_not (Finset.mem_union_right Sf (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    simp only [mkVec, h1, h2, t.2, ↓reduceDIte]
  have hsum_eq :
      (∑ x : Fin n → Bool,
          if (u, v) = (fun i ↦ x (f i), fun j ↦ x (g j)) then
            (pi (fun _ : Fin n ↦ coin p)) x
          else 0) =
        ∑ w : Srest → Bool, (pi (fun _ : Fin n ↦ coin p)) (mkVec w) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun w ↦ mkVec w) (fun x t ↦ x t.1) ?_ ?_ ?_ ?_ ?_
    · intro w _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · funext i; exact (hmk_f w i).symm
      · funext j; exact (hmk_g w j).symm
    · intro _ _; exact Finset.mem_univ _
    · intro w _
      funext t
      exact hmk_rest w t
    · intro x hx
      have hpair : (u, v) = (fun i ↦ x (f i), fun j ↦ x (g j)) := (Finset.mem_filter.mp hx).2
      have hu : ∀ i, u i = x (f i) := fun i ↦ congrFun (congrArg Prod.fst hpair) i
      have hv : ∀ j, v j = x (g j) := fun j ↦ congrFun (congrArg Prod.snd hpair) j
      funext t
      by_cases h1 : ∃ i, f i = t
      · simp only [mkVec, h1, ↓reduceDIte]
        rw [hu h1.choose, h1.choose_spec]
      · by_cases h2 : ∃ j, g j = t
        · simp only [mkVec, h1, h2, ↓reduceDIte]
          rw [hv h2.choose, h2.choose_spec]
        · have h3 : t ∈ Srest := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ t, fun ht ↦ ?_⟩
            rcases Finset.mem_union.mp ht with htf | htg
            · rcases Finset.mem_image.mp htf with ⟨i, _, hi⟩
              exact h1 ⟨i, hi⟩
            · rcases Finset.mem_image.mp htg with ⟨j, _, hj⟩
              exact h2 ⟨j, hj⟩
          simp only [mkVec, h1, h2, h3, ↓reduceDIte]
    · intro _ _; rfl
  refine (Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl).trans (hsum_eq.trans ?_)
  have hfac : ∀ w : Srest → Bool,
      (pi (fun _ : Fin n ↦ coin p)) (mkVec w) =
        ((pi (fun _ : Fin a ↦ coin p)) u * (pi (fun _ : Fin b ↦ coin p)) v) *
          ∏ t : Srest, coin p (w t) := by
    intro w
    rw [pi_apply, pi_apply, pi_apply, ← hunion, Finset.prod_union hSfg_rest,
      Finset.prod_union hSf_Sg]
    congr 1
    · congr 1
      · rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hf h)]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hmk_f]
      · rw [Finset.prod_image (fun j₁ _ j₂ _ h ↦ hg h)]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hmk_g]
    · rw [← Finset.prod_attach Srest]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [hmk_rest]
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum_rest : (∑ w : Srest → Bool, ∏ t : Srest, coin p (w t)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    simpa [tsum_fintype] using (coin p).tsum_coe
  rw [hsum_rest, mul_one]

/-- Under `hardDist n k p`, projecting onto two disjoint injective coordinate families yields
independent `hardDist` inputs. -/
theorem hardDist_map_disjoint_projCoords {n k a b : ℕ} (p : I)
    (f : Fin a → Fin n) (g : Fin b → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j, f i ≠ g j) :
    (hardDist n k p).toPMF.map (fun X ↦ (projCoords f X, projCoords g X)) =
      (hardDist a k p).toPMF.bind fun A ↦ (hardDist b k p).toPMF.map (A, ·) := by
  let pairFn : (Fin n → Bool) → (Fin a → Bool) × (Fin b → Bool) :=
    fun x ↦ (fun i ↦ x (f i), fun j ↦ x (g j))
  let unzip : (Fin k → (Fin a → Bool) × (Fin b → Bool)) → Input a k × Input b k :=
    fun Z ↦ (fun ℓ ↦ (Z ℓ).1, fun ℓ ↦ (Z ℓ).2)
  have hstep1 :
      (hardDist n k p).toPMF.map (fun X ↦ (projCoords f X, projCoords g X)) =
        (pi (fun _ : Fin k ↦ (pi (fun _ : Fin n ↦ coin p)).map pairFn)).map unzip := by
    rw [ProductDist.toPMF_eq_pi, pi_map, PMF.map_comp]
    rfl
  rw [hstep1]
  have hpair_eq :
      (fun _ : Fin k ↦ (pi (fun _ : Fin n ↦ coin p)).map pairFn) =
        fun _ : Fin k ↦
          (pi (fun _ : Fin a ↦ coin p)).bind fun u ↦ (pi (fun _ : Fin b ↦ coin p)).map (u, ·) := by
    funext _
    exact pi_coin_map_disjoint_pair p f g hf hg hdisj
  rw [hpair_eq]
  have hpi := pi_bind_pair (fun _ : Fin k ↦ pi (fun _ : Fin a ↦ coin p))
    (fun _ _ ↦ pi (fun _ : Fin b ↦ coin p))
  have ha : hardDist a k p = fun _ ↦ pi (fun _ : Fin a ↦ coin p) :=
    funext fun ℓ ↦ hardDist_apply a k p ℓ
  have hb : hardDist b k p = fun _ ↦ pi (fun _ : Fin b ↦ coin p) :=
    funext fun ℓ ↦ hardDist_apply b k p ℓ
  rw [ProductDist.toPMF_eq_pi, ProductDist.toPMF_eq_pi, ha, hb]
  exact hpi

/-- Under `hardDist n k p`, projecting onto any injective coordinate family `f : Fin a → Fin n`
yields `hardDist a k p`. -/
theorem hardDist_map_projCoords {n k a : ℕ} (p : I)
    (f : Fin a → Fin n) (hf : Function.Injective f) :
    (hardDist n k p).toPMF.map (projCoords f) = (hardDist a k p).toPMF := by
  have h := congrArg (PMF.map Prod.fst)
    (hardDist_map_disjoint_projCoords (k := k) (b := 0) p f Fin.elim0 hf
      (fun i ↦ Fin.elim0 i) (fun _ j ↦ Fin.elim0 j))
  rw [PMF.map_comp, PMF.map_bind] at h
  have hRHS :
      ((hardDist a k p).toPMF.bind fun A ↦
          ((hardDist 0 k p).toPMF.map (A, ·)).map Prod.fst) =
        (hardDist a k p).toPMF := by
    have hconst : ∀ A : Input a k,
        ((hardDist 0 k p).toPMF.map (A, ·)).map Prod.fst = PMF.pure A := by
      intro A
      rw [PMF.map_comp]
      change (hardDist 0 k p).toPMF.map (fun _ ↦ A) = PMF.pure A
      ext B
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hBA : B = A
      · subst hBA; simpa using (hardDist 0 k p).toPMF.tsum_coe
      · simp [hBA]
    simp_rw [hconst, PMF.bind_pure]
  simpa [Function.comp_def, hRHS] using h

/-- Coordinate index `b * m + i` for block `b : Fin B` of size `m` inside `Fin n`. -/
@[expose] def blockIdx {n : ℕ} (m B : ℕ) (hBm : B * m ≤ n) (b : Fin B) (i : Fin m) : Fin n :=
  ⟨b.val * m + i.val, by
    have hb : b.val + 1 ≤ B := b.isLt
    have hmul : (b.val + 1) * m ≤ B * m := Nat.mul_le_mul_right m hb
    linarith [i.isLt, hmul, hBm]⟩

theorem blockIdx_injective {n : ℕ} (m B : ℕ) (hBm : B * m ≤ n) (b : Fin B) :
    Function.Injective (blockIdx m B hBm b) := by
  intro i₁ i₂ h
  have hv := congrArg Fin.val h
  simp only [blockIdx] at hv
  exact Fin.ext (by omega)

/-- **Direct-sum superadditivity of mutual information across disjoint blocks** under
`hardDist n k p`, proved by induction using **Lemma 5** (`lemma5_condMutualInfo_of_indep`). -/
theorem sum_mutualInfo_blockProj_le {n k m B : ℕ} {τ : Type*} [Finite τ]
    (p : I) (hBm : B * m ≤ n) (T : Input n k → τ) :
    ∑ b : Fin B,
        mutualInfo ((hardDist n k p).toPMF.map fun X ↦
          (projCoords (blockIdx m B hBm b) X, T X)) ≤
      mutualInfo ((hardDist n k p).toPMF.map fun X ↦ (X, T X)) := by
  -- Induction on prefix count `r ≤ B`: `∑_{b < r} I(X_{M_b}; T) ≤ I(X_{[0, r*m)}; T)`.
  let prefIdx (r : ℕ) (hr : r ≤ B) (t : Fin (r * m)) : Fin n :=
    ⟨t.val, lt_of_lt_of_le t.isLt ((Nat.mul_le_mul_right m hr).trans hBm)⟩
  have hpref_inj : ∀ (r : ℕ) (hr : r ≤ B), Function.Injective (prefIdx r hr) := by
    intro r hr t₁ t₂ h
    exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
  have hind : ∀ (r : ℕ) (hr : r ≤ B),
      ∑ b : Fin r,
          mutualInfo ((hardDist n k p).toPMF.map fun X ↦
            (projCoords (blockIdx m B hBm ⟨b.val, lt_of_lt_of_le b.isLt hr⟩) X, T X)) ≤
        mutualInfo ((hardDist n k p).toPMF.map fun X ↦
          (projCoords (prefIdx r hr) X, T X)) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mutualInfo_nonneg _
    | succ r ih =>
      have hr' : r ≤ B := Nat.le_of_succ_le hr
      let bLast : Fin B := ⟨r, hr⟩
      let fA : Fin (r * m) → Fin n := prefIdx r hr'
      let fB : Fin m → Fin n := blockIdx m B hBm bLast
      have hdisj : ∀ i j, fA i ≠ fB j := by
        intro i j h
        have hv := congrArg Fin.val h
        simp only [fA, fB, prefIdx, blockIdx, bLast] at hv
        omega
      -- Independence of `X_{<r}` and `X_{M_r}` under `hardDist n k p`.
      have hindep :
          mutualInfo ((hardDist n k p).toPMF.map fun X ↦
            (projCoords fB X, projCoords fA X)) = 0 := by
        rw [hardDist_map_disjoint_projCoords p fB fA (blockIdx_injective m B hBm bLast)
          (hpref_inj r hr') (fun j i h ↦ hdisj i j h.symm)]
        exact mutualInfo_bind_map_prodMk _ _
      -- Apply chain rule + Lemma 5.
      have hchain := mutualInfo_map_prodMk_eq_add (hardDist n k p).toPMF
        (projCoords fA) (projCoords fB) T
      have hlem5 := lemma5_condMutualInfo_of_indep (hardDist n k p).toPMF
        (projCoords fB) (projCoords fA) T hindep
      have hnonneg :
          0 ≤ condMutualInfo ((hardDist n k p).toPMF.map fun X ↦
            (T X, projCoords fB X, projCoords fA X)) :=
        condMutualInfo_nonneg _
      -- Bijection between `(projCoords fA X, projCoords fB X)` and `projCoords (prefIdx (r+1)) X`.
      let comb : Input (r * m) k × Input m k → Input ((r + 1) * m) k :=
        fun ⟨U, V⟩ ℓ t ↦
          if h : t.val < r * m then U ℓ ⟨t.val, h⟩
          else V ℓ ⟨t.val - r * m, by
            have ht : t.val < r * m + m := by simpa [Nat.add_mul, one_mul] using t.isLt
            omega⟩
      have hcomb_inj : Function.Injective comb := by
        intro ⟨U₁, V₁⟩ ⟨U₂, V₂⟩ h
        refine Prod.ext (funext fun ℓ ↦ funext fun i ↦ ?_) (funext fun ℓ ↦ funext fun j ↦ ?_)
        · have hi : i.val < (r + 1) * m := by
            have := i.isLt; rw [Nat.add_mul, one_mul]; omega
          have h1 := congrFun (congrFun h ℓ) ⟨i.val, hi⟩
          simpa [comb, i.isLt] using h1
        · have hj : r * m + j.val < (r + 1) * m := by
            have := j.isLt; rw [Nat.add_mul, one_mul]; omega
          have hnot : ¬ (r * m + j.val < r * m) := by omega
          have h1 := congrFun (congrFun h ℓ) ⟨r * m + j.val, hj⟩
          simp only [comb, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
          exact h1
      have hcomb_eq : ∀ X : Input n k,
          comb (projCoords fA X, projCoords fB X) = projCoords (prefIdx (r + 1) hr) X := by
        intro X
        funext ℓ t
        by_cases h : t.val < r * m
        · simp [comb, h, projCoords, fA, prefIdx]
        · simp only [comb, h, ↓reduceDIte, projCoords, fB, blockIdx, bLast, prefIdx]
          congr 1
          ext
          simp only
          omega
      have hmi_eq :
          mutualInfo ((hardDist n k p).toPMF.map fun X ↦
              ((projCoords fA X, projCoords fB X), T X)) =
            mutualInfo ((hardDist n k p).toPMF.map fun X ↦
              (projCoords (prefIdx (r + 1) hr) X, T X)) := by
        rw [mutualInfo_map, mutualInfo_map]
        have he1 :
            entropy ((hardDist n k p).toPMF.map fun X ↦ (projCoords fA X, projCoords fB X)) =
              entropy ((hardDist n k p).toPMF.map fun X ↦ projCoords (prefIdx (r + 1) hr) X) := by
          have hcomp : (fun X ↦ projCoords (prefIdx (r + 1) hr) X) =
              comb ∘ (fun X ↦ (projCoords fA X, projCoords fB X)) :=
            funext fun X ↦ (hcomb_eq X).symm
          rw [hcomp, ← PMF.map_comp, entropy_map_of_injective _ hcomb_inj]
        have he2 :
            entropy ((hardDist n k p).toPMF.map fun X ↦
                ((projCoords fA X, projCoords fB X), T X)) =
              entropy ((hardDist n k p).toPMF.map fun X ↦
                (projCoords (prefIdx (r + 1) hr) X, T X)) := by
          have hcomp :
              (fun X ↦ (projCoords (prefIdx (r + 1) hr) X, T X)) =
                (Prod.map comb id) ∘ (fun X ↦ ((projCoords fA X, projCoords fB X), T X)) :=
            funext fun X ↦ by simp [Prod.map, hcomb_eq X]
          rw [hcomp, ← PMF.map_comp,
            entropy_map_of_injective _ (hcomb_inj.prodMap Function.injective_id)]
        rw [he1, he2]
      rw [Fin.sum_univ_castSucc]
      have hih :
          (∑ i : Fin r,
              mutualInfo ((hardDist n k p).toPMF.map fun X ↦
                (projCoords (blockIdx m B hBm ⟨i.castSucc.val,
                  lt_of_lt_of_le i.castSucc.isLt hr⟩) X, T X))) ≤
            mutualInfo ((hardDist n k p).toPMF.map fun X ↦ (projCoords fA X, T X)) := ih hr'
      have hlast :
          mutualInfo ((hardDist n k p).toPMF.map fun X ↦
              (projCoords (blockIdx m B hBm ⟨(Fin.last r).val,
                lt_of_lt_of_le (Fin.last r).isLt hr⟩) X, T X)) =
            mutualInfo ((hardDist n k p).toPMF.map fun X ↦ (projCoords fB X, T X)) := rfl
      linarith [hih, hlast, hchain, hlem5, hnonneg, hmi_eq]
  have hB := hind B le_rfl
  refine hB.trans ?_
  -- Data processing: `I(f X; T X) ≤ I((f X, X); T X) = I(X; T X)`.
  have hchain := mutualInfo_map_prodMk_eq_add (hardDist n k p).toPMF
    (projCoords (prefIdx B le_rfl)) (fun X ↦ X) T
  have hnn := condMutualInfo_nonneg
    ((hardDist n k p).toPMF.map fun X ↦ (projCoords (prefIdx B le_rfl) X, X, T X))
  have hpair_eq :
      mutualInfo ((hardDist n k p).toPMF.map fun X ↦
          ((projCoords (prefIdx B le_rfl) X, X), T X)) =
        mutualInfo ((hardDist n k p).toPMF.map fun X ↦ (X, T X)) := by
    rw [mutualInfo_map, mutualInfo_map]
    have hinj1 : Function.Injective (fun X : Input n k ↦ (projCoords (prefIdx B le_rfl) X, X)) :=
      fun _ _ h ↦ congrArg Prod.snd h
    have he1 :
        entropy ((hardDist n k p).toPMF.map fun X ↦ (projCoords (prefIdx B le_rfl) X, X)) =
          entropy (hardDist n k p).toPMF :=
      entropy_map_of_injective _ hinj1
    have he1' : entropy ((hardDist n k p).toPMF.map fun X ↦ X) = entropy (hardDist n k p).toPMF :=
      by rw [show (fun X : Input n k ↦ X) = id from rfl, PMF.map_id]
    have he2 :
        entropy ((hardDist n k p).toPMF.map fun X ↦
            ((projCoords (prefIdx B le_rfl) X, X), T X)) =
          entropy ((hardDist n k p).toPMF.map fun X ↦ (X, T X)) := by
      let enc : Input n k × τ → (Input (B * m) k × Input n k) × τ :=
        fun ⟨X, t⟩ ↦ ((projCoords (prefIdx B le_rfl) X, X), t)
      have henc_inj : Function.Injective enc := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [enc, Prod.mk.injEq] at h
        exact Prod.ext h.1.2 h.2
      have hcomp :
          (fun X ↦ ((projCoords (prefIdx B le_rfl) X, X), T X)) = enc ∘ (fun X ↦ (X, T X)) := rfl
      rw [hcomp, ← PMF.map_comp, entropy_map_of_injective _ henc_inj]
    rw [he1, he1', he2]
  linarith [hchain, hnn, hpair_eq]

/-! ### Shared weak-output helpers and zero-communication upper bound -/

/-- The event that a weak-output leaf decision `(decider, g)` on a block of `m` coordinates is
correct for every coordinate `i : Fin m`, where player `ℓ` holds `(Y^ℓ, R^ℓ)`. -/
@[expose] def weakBlockEvent {m k : ℕ} {R : Type*}
    (decider : Fin m → Fin k) (g : Fin m → (Fin m → Bool) × R → Bool) :
    Set (Fin k → (Fin m → Bool) × R) :=
  {Z | ∀ i : Fin m, g i (Z (decider i)) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i}

/-- Numeric convexity bound: for `S ∈ [1/2, 1]` and `c ≤ 46 / 100`,
`exp (-S) + c * S < 85 / 100`. -/
theorem exp_neg_add_mul_lt {S c : ℝ} (hS0 : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hc : c ≤ 46 / 100) :
    Real.exp (-S) + c * S < 85 / 100 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_neg1 : Real.exp (-1) < 37 / 100 := by
    rw [Real.exp_neg]
    calc
      (Real.exp 1)⁻¹ < (100 / 37 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith)
      _ = 37 / 100 := by norm_num
  have hexp_neg_half : Real.exp (-(1 / 2 : ℝ)) < 61 / 100 := by
    have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hlt : Real.exp (-(1 / 2 : ℝ)) ^ 2 < (61 / 100 : ℝ) ^ 2 := by
      rw [hsq]
      linarith [hexp_neg1]
    have hnn : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
    nlinarith
  let a : ℝ := 2 - 2 * S
  let b : ℝ := 2 * S - 1
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 1 := by simp only [a, b]; ring
  have hcomb : -S = a * (-(1 / 2 : ℝ)) + b * (-1) := by simp only [a, b]; ring
  have hconv : Real.exp (-S) ≤ a * Real.exp (-(1 / 2 : ℝ)) + b * Real.exp (-1) := by
    rw [hcomb]
    simpa [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (-(1 / 2 : ℝ))) (Set.mem_univ (-1)) ha hb hab
  have hcS : c * S ≤ (46 / 100) * S := mul_le_mul_of_nonneg_right hc (by linarith)
  have hS_decomp : S = a * (1 / 2) + b * 1 := by simp only [a, b]; ring
  have hbound :
      a * (Real.exp (-(1 / 2 : ℝ)) + 23 / 100) + b * (Real.exp (-1) + 46 / 100) <
        a * (85 / 100) + b * (85 / 100) := by
    have h1 : Real.exp (-(1 / 2 : ℝ)) + 23 / 100 < 85 / 100 := by linarith
    have h2 : Real.exp (-1) + 46 / 100 < 85 / 100 := by linarith
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, hb1]; linarith
    · have h1' : a * (Real.exp (-(1 / 2 : ℝ)) + 23 / 100) < a * (85 / 100) :=
        mul_lt_mul_of_pos_left h1 hapos
      have h2' : b * (Real.exp (-1) + 46 / 100) ≤ b * (85 / 100) :=
        mul_le_mul_of_nonneg_left h2.le hb
      linarith
  have hrhs : a * (85 / 100) + b * (85 / 100) = 85 / 100 := by
    rw [← add_mul, hab, one_mul]
  have hlin :
      a * Real.exp (-(1 / 2 : ℝ)) + b * Real.exp (-1) + (46 / 100) * S =
        a * (Real.exp (-(1 / 2 : ℝ)) + 23 / 100) + b * (Real.exp (-1) + 46 / 100) := by
    rw [hS_decomp]; ring
  linarith

/-- Total-variation event-difference bound: `Pr_p[E] - Pr_q[E] ≤ dist p q`. -/
theorem toOuterMeasure_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal ≤ dist p q := by
  classical
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq_sum_filter_lt]
  rw [← Finset.sum_sub_distrib]
  have hstep :
      (∑ a : α, ((if a ∈ E then (p a).toReal else 0) - (if a ∈ E then (q a).toReal else 0))) ≤
        ∑ a : α, max ((p a).toReal - (q a).toReal) 0 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : a ∈ E
    · simp only [ha, ↓reduceIte]
      exact le_max_left _ _
    · simp only [ha, ↓reduceIte, sub_self]
      exact le_max_right _ _
  have hmax :
      (∑ a : α, max ((p a).toReal - (q a).toReal) 0) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ (q a).toReal < (p a).toReal),
          ((p a).toReal - (q a).toReal) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hlt : (q a).toReal < (p a).toReal
    · rw [ite_eq_left hlt, max_eq_left (by linarith)]
    · rw [ite_eq_right hlt, max_eq_right (by linarith)]
  linarith

/-- Under any product distribution `pi Q` over players, if every player `ℓ ≠ j` has
`Pr[(Z ℓ).1 i = true]`, with product `∏_{ℓ ≠ j} Pr[(Z ℓ).1 i = true] ≤ B` for every `i ∈ G`,
then `Pr[weakBlockEvent ∧ Z j ∈ F_j^G] ≤ B * Pr[Z j ∈ F_j^G]`, where
`F_j^G = {z | ∃ i ∈ G, decider i = j ∧ g i z = true}`. -/
theorem prob_weakBlockEvent_inter_flag_le {m k : ℕ} {R : Type*} [Finite R]
    (Q : Fin k → PMF ((Fin m → Bool) × R))
    (decider : Fin m → Fin k) (g : Fin m → (Fin m → Bool) × R → Bool)
    (G : Finset (Fin m)) (B : ℝ) (j : Fin k)
    (hB : ∀ i ∈ G,
      (∏ ℓ ∈ Finset.univ.erase j, (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal) ≤ B) :
    let F : Set ((Fin m → Bool) × R) := {z | ∃ i ∈ G, decider i = j ∧ g i z = true}
    ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F})).toReal ≤
      B * ((Q j).toOuterMeasure F).toReal := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  intro F
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  -- Split `Fin k → α` into `(Z j, fun ℓ : {ℓ // ℓ ≠ j} ↦ Z ℓ)`.
  let α := (Fin m → Bool) × R
  let e : (Fin k → α) ≃ α × ({ℓ : Fin k // ℓ ≠ j} → α) :=
    { toFun := fun Z ↦ (Z j, fun ℓ ↦ Z ℓ.1)
      invFun := fun ⟨z, rest⟩ ℓ ↦ if h : ℓ = j then z else rest ⟨ℓ, h⟩
      left_inv := fun Z ↦ funext fun ℓ ↦ by by_cases h : ℓ = j <;> simp [h]
      right_inv := fun ⟨z, rest⟩ ↦ Prod.ext (by simp) (funext fun ℓ ↦ by simp [ℓ.2]) }
  have hpi_split : ∀ Z : Fin k → α,
      ((pi Q) Z).toReal =
        (Q j (Z j)).toReal * ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (Z ℓ.1)).toReal := by
    intro Z
    rw [pi_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase j) (p := fun ℓ ↦ ℓ ≠ j)
      (fun ℓ ↦ by simp) (fun ℓ ↦ (Q ℓ (Z ℓ)).toReal)
  have hsum_split :
      (∑ Z : Fin k → α,
          if Z ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then ((pi Q) Z).toReal else 0) =
        ∑ z : α, (Q j z).toReal *
          ∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
            if e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
            else 0 := by
    rw [Fintype.sum_equiv e _
      (fun p ↦ if e.symm p ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then
        ((pi Q) (e.symm p)).toReal else 0)
      (fun Z ↦ by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    have hZ : e.symm (z, rest) j = z := by simp [e]
    have hZ' : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j}, e.symm (z, rest) ℓ.1 = rest ℓ := fun ℓ ↦ by
      simp [e, ℓ.2]
    have hpi := hpi_split (e.symm (z, rest))
    simp only [hZ, hZ'] at hpi
    by_cases hm : e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F}
    · simp only [hm, ↓reduceIte, hpi]
    · simp only [hm, ↓reduceIte, mul_zero]
  have hcongr_lhs :
      (∑ a : Fin k → α,
          @ite ℝ (a ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F}) (Classical.propDecidable _)
            ((pi Q) a).toReal 0) =
        ∑ Z : Fin k → α,
          if Z ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then ((pi Q) Z).toReal else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hcongr_lhs, hsum_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ F
  · rw [ite_eq_left hz]
    -- Choose an index `i* ∈ G` with `decider i* = j` and `g i* z = true`.
    obtain ⟨iStar, hiG, hdec, hgz⟩ := hz
    have hinner :
        (∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
            if e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
            else 0) ≤ B := by
      have hle_bits :
          (∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
              if e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then
                ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
              else 0) ≤
            ∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
              if ∀ ℓ : {ℓ : Fin k // ℓ ≠ j}, (rest ℓ).1 iStar = true then
                ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
              else 0 := by
        refine Finset.sum_le_sum fun rest _ ↦ ?_
        by_cases hm : e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F}
        · have hall : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j}, (rest ℓ).1 iStar = true := by
            have hcorr := hm.1 iStar
            have hZ : e.symm (z, rest) (decider iStar) = z := by rw [hdec]; simp [e]
            rw [hZ, hgz] at hcorr
            have htrue : intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) iStar = true :=
              hcorr.symm
            rw [intersectionBit_eq_true_iff] at htrue
            intro ℓ
            simpa [e, ℓ.2] using htrue ℓ.1
          simp [hm, hall]
        · rw [ite_eq_right hm]
          split_ifs
          · exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          · exact le_rfl
      have hprod_eval :
          (∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
              if ∀ ℓ : {ℓ : Fin k // ℓ ≠ j}, (rest ℓ).1 iStar = true then
                ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
              else 0) =
            ∏ ℓ ∈ Finset.univ.erase j,
              (((Q ℓ).map Prod.fst).map (fun x ↦ x iStar) true).toReal := by
        have hsub_eq :
            (∏ ℓ ∈ Finset.univ.erase j,
                (((Q ℓ).map Prod.fst).map (fun x ↦ x iStar) true).toReal) =
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j},
                (((Q ℓ.1).map Prod.fst).map (fun x ↦ x iStar) true).toReal :=
          Finset.prod_subtype (Finset.univ.erase j) (p := fun ℓ ↦ ℓ ≠ j)
            (fun ℓ ↦ by simp)
            (fun ℓ ↦ (((Q ℓ).map Prod.fst).map (fun x ↦ x iStar) true).toReal)
        rw [hsub_eq]
        have hmarg_eq : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j},
            (((Q ℓ.1).map Prod.fst).map (fun x ↦ x iStar) true).toReal =
              ∑ w : α, if w.1 iStar = true then (Q ℓ.1 w).toReal else 0 := by
          intro ℓ
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : w.1 iStar = true <;> simp [hw]
        simp_rw [hmarg_eq]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        by_cases hall : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j}, (rest ℓ).1 iStar = true
        · rw [ite_eq_left hall]
          symm
          exact Finset.prod_congr rfl fun ℓ _ ↦ ite_eq_left (hall ℓ)
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨ℓ₀, hℓ₀⟩ := hall
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀)
      exact (hle_bits.trans hprod_eval.le).trans (hB iStar hiG)
    calc
      (Q j z).toReal * _ ≤ (Q j z).toReal * B :=
        mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
      _ = B * (Q j z).toReal := mul_comm _ _
  · rw [ite_eq_right hz, mul_zero]
    have hzero :
        (∑ rest : {ℓ : Fin k // ℓ ≠ j} → α,
            if e.symm (z, rest) ∈ weakBlockEvent decider g ∩ {Z | Z j ∈ F} then
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j}, (Q ℓ.1 (rest ℓ)).toReal
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      have hnot : e.symm (z, rest) ∉ weakBlockEvent decider g ∩ {Z | Z j ∈ F} := by
        intro hm
        have hmem : e.symm (z, rest) j ∈ F := hm.2
        exact hz (by simpa [e] using hmem)
      simp [hnot]
    rw [hzero, mul_zero]

/-- **Subcases 2a & 2c combined**: under any product distribution `pi Q` over players, if every
coordinate `i ∈ G` satisfies `∏_{ℓ ≠ j} Pr[(Z ℓ).1 i = true] ≤ B` with `B ≤ 46 / 100`, and the
sum of per-player flag probabilities `q_j = Pr[Z j ∈ F_j^G]` is at least `1 / 2`, then
`Pr_{pi Q}[weakBlockEvent decider g] < 86 / 100`. -/
theorem weakBlockEvent_lt_of_sum_flag_ge_half {m k : ℕ} {R : Type*} [Finite R]
    (Q : Fin k → PMF ((Fin m → Bool) × R))
    (decider : Fin m → Fin k) (g : Fin m → (Fin m → Bool) × R → Bool)
    (G : Finset (Fin m)) (B : ℝ) (hB_le : B ≤ 46 / 100)
    (hB : ∀ j : Fin k, ∀ i ∈ G,
      (∏ ℓ ∈ Finset.univ.erase j, (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal) ≤ B)
    (hsum : (1 / 2 : ℝ) ≤
      ∑ j : Fin k, ((Q j).toOuterMeasure {z | ∃ i ∈ G, decider i = j ∧ g i z = true}).toReal) :
    ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal < 86 / 100 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let α := (Fin m → Bool) × R
  let F (j : Fin k) : Set α := {z | ∃ i ∈ G, decider i = j ∧ g i z = true}
  let q (j : Fin k) : ℝ := ((Q j).toOuterMeasure (F j)).toReal
  have hq_nn : ∀ j, 0 ≤ q j := fun _ ↦ ENNReal.toReal_nonneg
  have hq_le1 : ∀ j, q j ≤ 1 := fun j ↦ by
    rw [show q j = ((Q j).toOuterMeasure (F j)).toReal from rfl, toOuterMeasure_apply_toReal,
      ← sum_toReal (Q j)]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hflag : ∀ j : Fin k,
      ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal ≤ B * q j :=
    fun j ↦ prob_weakBlockEvent_inter_flag_le Q decider g G B j (hB j)
  -- Helper: probability of a coordinate rectangle `{Z | ∀ j ∈ S, Z j ∉ F j}`.
  have hrect_compl : ∀ S : Finset (Fin k),
      ((pi Q).toOuterMeasure {Z | ∀ j ∈ S, Z j ∉ F j}).toReal = ∏ j ∈ S, (1 - q j) := by
    intro S
    rw [toOuterMeasure_apply_toReal]
    have hfactor : ∀ j : Fin k,
        (∑ z : α, if (j ∈ S → z ∉ F j) then (Q j z).toReal else 0) =
          if j ∈ S then 1 - q j else 1 := by
      intro j
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        have hsum1 : ∑ z : α, (Q j z).toReal = 1 := sum_toReal (Q j)
        have hcompl :
            (∑ z : α, if z ∉ F j then (Q j z).toReal else 0) +
                (∑ z : α, if z ∈ F j then (Q j z).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← hsum1]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z ∈ F j <;> simp [hz]
        have hq_eq : q j = ∑ z : α, if z ∈ F j then (Q j z).toReal else 0 := by
          refine (toOuterMeasure_apply_toReal (Q j) (F j)).trans ?_
          exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> rfl
        have hsum_eq :
            (∑ z : α, if (j ∈ S → z ∉ F j) then (Q j z).toReal else 0) =
              ∑ z : α, if z ∉ F j then (Q j z).toReal else 0 :=
          Finset.sum_congr rfl fun z _ ↦ by simp [hj]
        linarith
      · rw [ite_eq_right hj]
        simpa [hj] using sum_toReal (Q j)
    have hprod_sum :
        (∑ Z : Fin k → α,
            if Z ∈ {Z : Fin k → α | ∀ j ∈ S, Z j ∉ F j} then ((pi Q) Z).toReal else 0) =
          ∏ j : Fin k, ∑ z : α, if (j ∈ S → z ∉ F j) then (Q j z).toReal else 0 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      by_cases hZ : ∀ j ∈ S, Z j ∉ F j
      · have hm : Z ∈ {Z : Fin k → α | ∀ j ∈ S, Z j ∉ F j} := hZ
        rw [ite_eq_left hm, pi_apply, ENNReal.toReal_prod]
        symm
        exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (fun hj ↦ hZ j hj)
      · have hm : Z ∉ {Z : Fin k → α | ∀ j ∈ S, Z j ∉ F j} := hZ
        rw [ite_eq_right hm]
        push Not at hZ
        obtain ⟨j₀, hj₀, hmem⟩ := hZ
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (fun h ↦ h hj₀ hmem))
    have hstep :
        (∑ Z : Fin k → α,
            if Z ∈ {Z : Fin k → α | ∀ j ∈ S, Z j ∉ F j} then ((pi Q) Z).toReal else 0) =
          ∏ j ∈ S, (1 - q j) := by
      rw [hprod_sum]
      simp_rw [hfactor]
      simp
    convert hstep using 1
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    split_ifs <;> rfl
  -- Helper: union bound on `weakBlockEvent` via any subset `S ⊆ Fin k`.
  have hunion_bound : ∀ S : Finset (Fin k),
      ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤
        (∏ j ∈ S, (1 - q j)) + B * ∑ j ∈ S, q j := by
    intro S
    let _ : MeasurableSpace (Fin k → α) := ⊤
    have _ : MeasurableSingletonClass (Fin k → α) := ⟨fun _ ↦ trivial⟩
    have hcov :
        weakBlockEvent decider g ⊆
          {Z | ∀ j ∈ S, Z j ∉ F j} ∪
            ⋃ j ∈ S, (weakBlockEvent decider g ∩ {Z | Z j ∈ F j}) := by
      intro Z hZ
      by_cases hall : ∀ j ∈ S, Z j ∉ F j
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨j, hjS, hmem⟩ := hall
        exact Or.inr (Set.mem_biUnion hjS ⟨hZ, hmem⟩)
    have hmu :
        (pi Q).toMeasure (weakBlockEvent decider g) ≤
          (pi Q).toMeasure
            ({Z | ∀ j ∈ S, Z j ∉ F j} ∪
              ⋃ j ∈ S, (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) :=
      MeasureTheory.measure_mono hcov
    have hmu2 := hmu.trans (MeasureTheory.measure_union_le _ _)
    have hbi := MeasureTheory.measure_biUnion_finset_le (μ := (pi Q).toMeasure) S
      (fun j ↦ weakBlockEvent decider g ∩ {Z | Z j ∈ F j})
    have htot := hmu2.trans (add_le_add le_rfl hbi)
    have hreal :
        ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤
          ((pi Q).toOuterMeasure {Z | ∀ j ∈ S, Z j ∉ F j}).toReal +
            ∑ j ∈ S,
              ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal := by
      have hne1 : (pi Q).toMeasure {Z | ∀ j ∈ S, Z j ∉ F j} ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have hne2 : (∑ j ∈ S, (pi Q).toMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun j _ ↦ MeasureTheory.measure_lt_top _ _).ne
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htot
      rw [ENNReal.toReal_add hne1 hne2,
        ENNReal.toReal_sum (fun j _ ↦ MeasureTheory.measure_ne_top _ _)] at h1
      simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        (Set.to_countable _).measurableSet] using h1
    rw [hrect_compl S] at hreal
    have hsum_le :
        (∑ j ∈ S, ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal) ≤
          B * ∑ j ∈ S, q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hflag j
    linarith
  by_cases hbig : ∃ j : Fin k, (1 / 2 : ℝ) ≤ q j
  · -- Subcase 2a: some player has `q_j ≥ 1 / 2`.
    obtain ⟨j₀, hj₀⟩ := hbig
    have h1 := hunion_bound {j₀}
    simp only [Finset.prod_singleton, Finset.sum_singleton] at h1
    have h2 : 1 - q j₀ + B * q j₀ ≤ 1 - (54 / 100) * q j₀ := by
      have := mul_le_mul_of_nonneg_right hB_le (hq_nn j₀)
      linarith
    linarith
  · -- Subcase 2c: every `q_j < 1 / 2` and `∑ q_j ≥ 1 / 2`.
    push Not at hbig
    let P (r : ℕ) : Prop := (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < r), q j
    have hPk : P k := by
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
        ext j; simp
      change (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < k), q j
      rw [hfilt]
      exact hsum
    let r : ℕ := Nat.find ⟨k, hPk⟩
    have hr_spec : P r := Nat.find_spec ⟨k, hPk⟩
    have hr_le : r ≤ k := Nat.find_min' ⟨k, hPk⟩ hPk
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hP0 : P 0 := hr0 ▸ hr_spec
      simp [P] at hP0
      norm_num at hP0
    let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < r)
    let S' : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.val < r - 1)
    let jLast : Fin k := ⟨r - 1, by omega⟩
    have hS_split : S = insert jLast S' := by
      ext j
      simp only [S, S', jLast, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hjLast_not : jLast ∉ S' := by simp [S', jLast]
    have hS'_lt : ∑ j ∈ S', q j < 1 / 2 := by
      have hnot : ¬ P (r - 1) := Nat.find_min ⟨k, hPk⟩ (by omega)
      exact lt_of_not_ge hnot
    have hS_ge : (1 / 2 : ℝ) ≤ ∑ j ∈ S, q j := hr_spec
    have hS_lt1 : ∑ j ∈ S, q j < 1 := by
      rw [hS_split, Finset.sum_insert hjLast_not]
      linarith [hbig jLast, hS'_lt]
    have hprod_le : (∏ j ∈ S, (1 - q j)) ≤ Real.exp (-(∑ j ∈ S, q j)) := by
      calc
        ∏ j ∈ S, (1 - q j)
            ≤ ∏ j ∈ S, Real.exp (-(q j)) :=
              Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hq_le1 j))
                (fun j _ ↦ by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(q j)))
        _ = Real.exp (∑ j ∈ S, -(q j)) := (Real.exp_sum S _).symm
        _ = Real.exp (-(∑ j ∈ S, q j)) := by rw [Finset.sum_neg_distrib]
    have h1 := hunion_bound S
    have h2 := exp_neg_add_mul_lt hS_ge hS_lt1.le hB_le
    linarith

/-- **Step 3 (Zero-communication weak-output upper bound)**: under ANY player-product distribution
`pi Q` whose `Y`-marginal is `(hardDist m k p).toPMF` (with `k ≥ 2`, `p^k ≤ 1/2`, `m * p^k ≥ 1`),
no local weak-output strategy `(decider,
  g)` achieves correctness probability exceeding `86 / 100`. -/
theorem zeroComm_weak_prob_le {m k : ℕ} {R : Type*} [Finite R] {p : I}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hp_pk : (p : ℝ) ^ k ≤ 1 / 2) (hmpk : 1 ≤ (m : ℝ) * (p : ℝ) ^ k)
    (Q : Fin k → PMF ((Fin m → Bool) × R))
    (hQ_marg : ∀ j : Fin k, (Q j).map Prod.fst = pi (fun _ : Fin m ↦ coin p))
    (decider : Fin m → Fin k) (g : Fin m → (Fin m → Bool) × R → Bool) :
    ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤ 86 / 100 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let α := (Fin m → Bool) × R
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hbit_marg : ∀ (ℓ : Fin k) (i : Fin m),
      (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal = (p : ℝ) := by
    intro ℓ i
    rw [hQ_marg ℓ, pi_map_eval, coin_apply_toReal]
    simp
  have hprod_other : ∀ (j : Fin k) (i : Fin m),
      (∏ ℓ ∈ Finset.univ.erase j, (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal) =
        (p : ℝ) ^ (k - 1) := by
    intro j i
    simp_rw [hbit_marg]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  by_cases hlarge : (1 / 5 : ℝ) ≤ (p : ℝ) ^ k
  · -- Case 1: `p^k ≥ 1/5`; coordinate `0` alone forces error > 14/100.
    let i0 : Fin m := ⟨0, by omega⟩
    let j0 : Fin k := decider i0
    have hpk1_sq : ((p : ℝ) ^ (k - 1)) ^ 2 ≤ (p : ℝ) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hp0 hp1 (by omega)
    have hpk1_lt : (p : ℝ) ^ (k - 1) < 71 / 100 := by
      have hsq : ((p : ℝ) ^ (k - 1)) ^ 2 < (71 / 100 : ℝ) ^ 2 := by linarith
      have hnn : 0 ≤ (p : ℝ) ^ (k - 1) := pow_nonneg hp0 _
      nlinarith
    have hp_min_gt : (14 / 100 : ℝ) < (p : ℝ) * min ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k -
      1)) := by
      by_cases hhalf : (p : ℝ) ^ (k - 1) ≤ 1 / 2
      · rw [min_eq_left (by linarith)]
        have hmul : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        linarith
      · push Not at hhalf
        rw [min_eq_right (by linarith)]
        have hp_gt_half : (1 / 2 : ℝ) < (p : ℝ) := by
          have hle : (p : ℝ) ^ (k - 1) ≤ (p : ℝ) := by
            simpa using pow_le_pow_of_le_one hp0 hp1 (show 1 ≤ k - 1 by omega)
          linarith
        have h1_gt : (29 / 100 : ℝ) < 1 - (p : ℝ) ^ (k - 1) := by linarith
        nlinarith
    -- Upper-bound `Pr[weakBlockEvent]` by `Pr[g i0 (Z j0) = S_{i0}(Z)]`.
    have hsub : weakBlockEvent decider g ⊆
        {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} :=
      fun Z hZ ↦ hZ i0
    have hmono :
        ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤
          ((pi Q).toOuterMeasure {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((pi Q).toOuterMeasure.mono hsub)
    refine hmono.trans ?_
    rw [toOuterMeasure_apply_toReal]
    let e : (Fin k → α) ≃ α × ({ℓ : Fin k // ℓ ≠ j0} → α) :=
      { toFun := fun Z ↦ (Z j0, fun ℓ ↦ Z ℓ.1)
        invFun := fun ⟨z, rest⟩ ℓ ↦ if h : ℓ = j0 then z else rest ⟨ℓ, h⟩
        left_inv := fun Z ↦ funext fun ℓ ↦ by by_cases h : ℓ = j0 <;> simp [h]
        right_inv := fun ⟨z, rest⟩ ↦ Prod.ext (by simp) (funext fun ℓ ↦ by simp [ℓ.2]) }
    have hsplit :
        (∑ Z : Fin k → α,
            if Z ∈ {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} then
              ((pi Q) Z).toReal
            else 0) =
          ∑ z : α, (Q j0 z).toReal *
            ∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
              if g i0 z = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 then
                ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
              else 0 := by
      rw [Fintype.sum_equiv e _
        (fun p ↦ if e.symm p ∈ {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} then
          ((pi Q) (e.symm p)).toReal else 0)
        (fun Z ↦ by simp), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      have hZ : e.symm (z, rest) j0 = z := by simp [e]
      have hpi : ((pi Q) (e.symm (z, rest))).toReal =
          (Q j0 z).toReal * ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal := by
        rw [pi_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hZ]
        congr 1
        rw [Finset.prod_subtype (Finset.univ.erase j0) (p := fun ℓ ↦ ℓ ≠ j0)
          (fun ℓ ↦ by simp) (fun ℓ ↦ (Q ℓ (e.symm (z, rest) ℓ)).toReal)]
        exact Finset.prod_congr rfl fun ℓ _ ↦ by simp [e, ℓ.2]
      by_cases hm : g i0 z = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0
      · have hm' : e.symm (z, rest) ∈
            {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} := by
          simpa [hZ] using hm
        simp only [hm, hm', ↓reduceIte, hpi]
      · have hm' : e.symm (z, rest) ∉
            {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} := by
          simpa [hZ] using hm
        simp only [hm, hm', ↓reduceIte, mul_zero]
    have hcongr_lhs :
        (∑ a : Fin k → α,
            @ite ℝ (a ∈ {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0})
              (Classical.propDecidable _) ((pi Q) a).toReal 0) =
          ∑ Z : Fin k → α,
            if Z ∈ {Z | g i0 (Z j0) = intersectionBit (fun ℓ ↦ (Z ℓ).1) i0} then
              ((pi Q) Z).toReal
            else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    rw [hcongr_lhs, hsplit]
    -- Compute inner sum for `z.1 i0 = true` vs `false`.
    have hrest_sum1 :
        (∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
            ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal) = 1 := by
      rw [← Fintype.prod_sum (fun (ℓ : {ℓ : Fin k // ℓ ≠ j0}) (w : α) ↦ (Q ℓ.1 w).toReal)]
      exact Finset.prod_eq_one fun ℓ _ ↦ sum_toReal (Q ℓ.1)
    have hrest_alltrue :
        (∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
            if ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (rest ℓ).1 i0 = true then
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
            else 0) = (p : ℝ) ^ (k - 1) := by
      have hsub_eq :
          (∏ ℓ ∈ Finset.univ.erase j0,
              (((Q ℓ).map Prod.fst).map (fun x ↦ x i0) true).toReal) =
            ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0},
              (((Q ℓ.1).map Prod.fst).map (fun x ↦ x i0) true).toReal :=
        Finset.prod_subtype (Finset.univ.erase j0) (p := fun ℓ ↦ ℓ ≠ j0)
          (fun ℓ ↦ by simp)
          (fun ℓ ↦ (((Q ℓ).map Prod.fst).map (fun x ↦ x i0) true).toReal)
      rw [← hprod_other j0 i0, hsub_eq]
      have hmarg_eq : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0},
          (((Q ℓ.1).map Prod.fst).map (fun x ↦ x i0) true).toReal =
            ∑ w : α, if w.1 i0 = true then (Q ℓ.1 w).toReal else 0 := by
        intro ℓ
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : w.1 i0 = true <;> simp [hw]
      simp_rw [hmarg_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      by_cases hall : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (rest ℓ).1 i0 = true
      · rw [ite_eq_left hall]
        symm; exact Finset.prod_congr rfl fun ℓ _ ↦ ite_eq_left (hall ℓ)
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨ℓ₀, hℓ₀⟩ := hall
        symm; exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀)
    have hinner_le : ∀ z : α,
        (∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
            if g i0 z = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 then
              ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
            else 0) ≤
          if z.1 i0 = true then max ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) else 1 := by
      intro z
      by_cases hz : z.1 i0 = true
      · rw [ite_eq_left hz]
        have hbit_iff : ∀ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
            intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 = true ↔
              ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (rest ℓ).1 i0 = true := by
          intro rest
          rw [intersectionBit_eq_true_iff]
          constructor
          · intro hall ℓ; simpa [e, ℓ.2] using hall ℓ.1
          · intro hall ℓ
            by_cases hℓ : ℓ = j0
            · subst hℓ; simpa [e] using hz
            · simpa [e, hℓ] using hall ⟨ℓ, hℓ⟩
        cases hgz : g i0 z
        · have heq :
              (∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
                  if false = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 then
                    ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
                  else 0) = 1 - (p : ℝ) ^ (k - 1) := by
            rw [← hrest_sum1, ← hrest_alltrue]
            refine eq_sub_of_add_eq ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun rest _ ↦ ?_
            by_cases hall : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (rest ℓ).1 i0 = true
            · have ht := (hbit_iff rest).mpr hall
              rw [ite_eq_left hall, ht]; simp
            · have hf : intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 = false :=
                Bool.eq_false_iff.mpr fun ht ↦ hall ((hbit_iff rest).mp ht)
              rw [ite_eq_right hall, hf]; simp
          rw [heq]; exact le_max_right _ _
        · have heq :
              (∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
                  if true = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 then
                    ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
                  else 0) = (p : ℝ) ^ (k - 1) := by
            rw [← hrest_alltrue]
            refine Finset.sum_congr rfl fun rest _ ↦ ?_
            by_cases hall : ∀ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (rest ℓ).1 i0 = true
            · rw [ite_eq_left hall, (hbit_iff rest).mpr hall]; simp
            · have hf : intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 = false :=
                Bool.eq_false_iff.mpr fun ht ↦ hall ((hbit_iff rest).mp ht)
              rw [ite_eq_right hall, hf]; simp
          rw [heq]; exact le_max_left _ _
      · rw [ite_eq_right hz, ← hrest_sum1]
        refine Finset.sum_le_sum fun rest _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have htotal :
        (∑ z : α, (Q j0 z).toReal *
            ∑ rest : {ℓ : Fin k // ℓ ≠ j0} → α,
              if g i0 z = intersectionBit (fun ℓ ↦ (e.symm (z, rest) ℓ).1) i0 then
                ∏ ℓ : {ℓ : Fin k // ℓ ≠ j0}, (Q ℓ.1 (rest ℓ)).toReal
              else 0) ≤
          1 - (p : ℝ) * min ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) := by
      calc
        _ ≤ ∑ z : α, (Q j0 z).toReal *
              (if z.1 i0 = true then max ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) else 1) :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (hinner_le z) ENNReal.toReal_nonneg
        _ = (∑ z : α, (Q j0 z).toReal) -
              (∑ z : α, if z.1 i0 = true then (Q j0 z).toReal else 0) *
                min ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            have hminmax :
                max ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) +
                  min ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) = 1 := by
              rw [max_add_min]; ring
            by_cases hz : z.1 i0 = true
            · simp only [hz, ↓reduceIte]
              have hmul := congrArg (fun t ↦ (Q j0 z).toReal * t) hminmax
              linarith
            · simp [hz]
        _ = 1 - (p : ℝ) * min ((p : ℝ) ^ (k - 1)) (1 - (p : ℝ) ^ (k - 1)) := by
            rw [sum_toReal (Q j0)]
            have hmarg0 :
                (∑ z : α, if z.1 i0 = true then (Q j0 z).toReal else 0) = (p : ℝ) := by
              rw [← hbit_marg j0 i0, PMF.map_comp, PMF.map_apply, tsum_fintype,
                ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hz : z.1 i0 = true <;> simp [hz]
            rw [hmarg0]
    linarith
  · -- Case 2: `p^k < 1/5`, so `p^(k-1) < 45/100`.
    push Not at hlarge
    have hpk1_sq : ((p : ℝ) ^ (k - 1)) ^ 2 ≤ (p : ℝ) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hp0 hp1 (by omega)
    have hpk1_lt : (p : ℝ) ^ (k - 1) < 45 / 100 := by
      have hsq : ((p : ℝ) ^ (k - 1)) ^ 2 < (45 / 100 : ℝ) ^ 2 := by linarith
      have hnn : 0 ≤ (p : ℝ) ^ (k - 1) := pow_nonneg hp0 _
      nlinarith
    let F (j : Fin k) : Set α := {z | ∃ i : Fin m, decider i = j ∧ g i z = true}
    let q (j : Fin k) : ℝ := ((Q j).toOuterMeasure (F j)).toReal
    by_cases hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin k, q j
    · -- Subcases 2a & 2c: direct application of `weakBlockEvent_lt_of_sum_flag_ge_half`.
      have hlt := weakBlockEvent_lt_of_sum_flag_ge_half Q decider g Finset.univ ((p : ℝ) ^ (k - 1))
        (by linarith) (fun j i _ ↦ (hprod_other j i).le) (by
          simpa [F, q] using hsum_ge)
      exact hlt.le
    · -- Subcase 2b: `∑ q_j < 1 / 2`.
      push Not at hsum_ge
      let _ : MeasurableSpace (Fin k → α) := ⊤
      have _ : MeasurableSingletonClass (Fin k → α) := ⟨fun _ ↦ trivial⟩
      have hcov :
          weakBlockEvent decider g ⊆
            {Z | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} ∪
              ⋃ j ∈ (Finset.univ : Finset (Fin k)),
                (weakBlockEvent decider g ∩ {Z | Z j ∈ F j}) := by
        intro Z hZ
        by_cases hall : ∀ j : Fin k, Z j ∉ F j
        · left
          intro i
          have hnot := hall (decider i)
          have hgf : g i (Z (decider i)) = false := by
            by_contra ht
            exact hnot ⟨i, rfl, Bool.eq_true_of_not_eq_false ht⟩
          rw [← hZ i, hgf]
        · right
          push Not at hall
          obtain ⟨j, hmem⟩ := hall
          exact Set.mem_biUnion (Finset.mem_univ j) ⟨hZ, hmem⟩
      have hmu :
          (pi Q).toMeasure (weakBlockEvent decider g) ≤
            (pi Q).toMeasure
              ({Z | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} ∪
                ⋃ j ∈ (Finset.univ : Finset (Fin k)),
                  (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) :=
        MeasureTheory.measure_mono hcov
      have hmu2 := hmu.trans (MeasureTheory.measure_union_le _ _)
      have hbi := MeasureTheory.measure_biUnion_finset_le (μ := (pi Q).toMeasure)
        (Finset.univ : Finset (Fin k))
        (fun j ↦ weakBlockEvent decider g ∩ {Z | Z j ∈ F j})
      have htot := hmu2.trans (add_le_add le_rfl hbi)
      have hreal :
          ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤
            ((pi Q).toOuterMeasure
                {Z | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}).toReal +
              ∑ j : Fin k,
                ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal := by
        have hne1 : (pi Q).toMeasure
            {Z | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} ≠ ⊤ :=
          MeasureTheory.measure_ne_top _ _
        have hne2 : (∑ j : Fin k,
            (pi Q).toMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) ≠ ⊤ :=
          (ENNReal.sum_lt_top.mpr fun j _ ↦ MeasureTheory.measure_lt_top _ _).ne
        have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htot
        rw [ENNReal.toReal_add hne1 hne2,
          ENNReal.toReal_sum (fun j _ ↦ MeasureTheory.measure_ne_top _ _)] at h1
        simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
          (Set.to_countable _).measurableSet] using h1
      -- Bound the empty-intersection event by `(1 - p^k)^m ≤ exp(-1) < 37/100`.
      have hempty_eq :
          ((pi Q).toOuterMeasure
              {Z | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}).toReal =
            (1 - (p : ℝ) ^ k) ^ m := by
        have hmapY : (pi Q).map (fun Z ℓ ↦ (Z ℓ).1) = (hardDist m k p).toPMF := by
          rw [ProductDist.toPMF_eq_pi, ← pi_map]
          congr 1; funext j; exact hQ_marg j
        have hmapS : (pi Q).map (fun Z ↦ intersection (fun ℓ ↦ (Z ℓ).1)) =
            pi (fun _ : Fin m ↦ coin ⟨(p : ℝ) ^ k, pow_nonneg hp0 k, pow_le_one₀ hp0 hp1⟩) := by
          rw [← hardDist_map_intersection m k p, ← hmapY, PMF.map_comp]
          rfl
        have hpre :
            {Z : Fin k → α | ∀ i : Fin m, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} =
              (fun Z ↦ intersection (fun ℓ ↦ (Z ℓ).1)) ⁻¹' {fun _ : Fin m ↦ false} := by
          ext Z
          simp [intersection_apply, funext_iff]
        rw [hpre]
        have hmeas_pre :
            (pi Q).toOuterMeasure
                ((fun Z ↦ intersection (fun ℓ ↦ (Z ℓ).1)) ⁻¹' {fun _ : Fin m ↦ false}) =
              ((pi Q).map (fun Z ↦ intersection (fun ℓ ↦ (Z ℓ).1))) (fun _ : Fin m ↦ false) := by
          rw [toOuterMeasure_eq_tsum_mul_indicator, PMF.map_apply]
          refine tsum_congr fun Z ↦ ?_
          by_cases hZ : intersection (fun ℓ ↦ (Z ℓ).1) = fun _ ↦ false
          · simp [hZ]
          · simp [hZ, Ne.symm hZ]
        rw [hmeas_pre, hmapS, pi_apply, ENNReal.toReal_prod]
        simp [coin_apply_toReal]
      have hempty_lt : (1 - (p : ℝ) ^ k) ^ m < 37 / 100 := by
        have h1 : (1 - (p : ℝ) ^ k) ^ m ≤ Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) := by
          calc
            (1 - (p : ℝ) ^ k) ^ m
                ≤ (Real.exp (-((p : ℝ) ^ k))) ^ m :=
                  pow_le_pow_left₀ (by linarith)
                    (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((p : ℝ) ^ k)))
                    m
            _ = Real.exp ((m : ℝ) * -((p : ℝ) ^ k)) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) := by ring_nf
        have h2 : Real.exp (-((m : ℝ) * (p : ℝ) ^ k)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_neg1 : Real.exp (-1) < 37 / 100 := by
          rw [Real.exp_neg]
          calc
            (Real.exp 1)⁻¹ < (100 / 37 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
            _ = 37 / 100 := by norm_num
        linarith
      have hflag_sum :
          (∑ j : Fin k,
              ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal) ≤
            (p : ℝ) ^ (k - 1) * ∑ j : Fin k, q j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := prob_weakBlockEvent_inter_flag_le Q decider g Finset.univ ((p : ℝ) ^ (k - 1)) j
          (fun i _ ↦ (hprod_other j i).le)
        dsimp only at h1
        have hF_eq :
            {z : α | ∃ i ∈ (Finset.univ : Finset (Fin m)), decider i = j ∧ g i z = true} = F j := by
          ext z; simp [F]
        rw [hF_eq] at h1
        exact h1
      have hflag_bound : (p : ℝ) ^ (k - 1) * ∑ j : Fin k, q j ≤ (45 / 100) * (1 / 2) :=
        mul_le_mul hpk1_lt.le hsum_ge.le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (by norm_num)
      linarith

end Papers.lipics_icalp_2023_95

