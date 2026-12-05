module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zacharie Ales, Sourour Elloumi, "Compact
   MILP formulations for the $p$-center problem", arXiv:2302.04591,
   https://arxiv.org/abs/2302.04591, DOI: https://doi.org/10.1007/978-3-319-96151-4_2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04591.Defs

/-!
# Two-Step Resolution Algorithm, Reduction Rules, and $LB^*$ Equivalence

Formalizes the preprocessing bounds $LB_0, UB_0$, distance clamping, dominated facility and
dominated client reduction rules, next-distance rounding, and the two-step resolution algorithm
of Ales and Elloumi, together with its equivalence to Elloumi–Labbé–Pochet's $LB^*$ bound when
instantiated with formulation $(P_2)$.

## Main declarations

* `lb0`, `ub0`: initial lower and upper bounds $LB_0 = \max_i \min_j d_{ij}$ and
  $UB_0 = \min_j \max_i d_{ij}$.
* `clampDistances`: distance matrix transformation replacing $d_{ij} < lb$ by $lb$ and
  $d_{ij} > ub$ by $ub + 1$.
* `IsDominatedFacility`, `removeFacility`, `IsDominatedClient`, `removeClient`: dominance
  reduction rules preserving optimal radius.
* `roundUpToDist`: next-distance rounding $\min \{D^k \mid v \le D^k\}$.
* `step1Iter`, `step1Bound`, `twoStepAlgorithm`: Step 1 iterative LP lower-bound lifting and
  Step 2 exact optimization.
* `elloumiLBStar`, `step1FixedPoint_eq_elloumiLBStar`: equivalence of the Step 1 fixed point
  over $(P_2)$ with Elloumi–Labbé–Pochet's fractional set-covering bound $LB^*$.
-/

namespace Papers.arxiv_2302_04591

@[expose] public section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Initial Lower and Upper Bounds $LB_0$ and $UB_0$ -/

/-- Initial lower bound $LB_0 = \max_{i \in \mathcal{N}} \min_{j \in \mathcal{M}} d_{ij}$ on the
optimal $p$-center radius. -/
noncomputable def lb0 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.inf' Finset.univ_nonempty (I.dist i)

/-- Initial upper bound $UB_0 = \min_{j \in \mathcal{M}} \max_{i \in \mathcal{N}} d_{ij}$ on the
optimal $p$-center radius (achieved by opening a single best facility). -/
noncomputable def ub0 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ I.dist i j

lemma lb0_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    lb0 I = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty (I.dist i) :=
  rfl

lemma ub0_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    ub0 I = Finset.univ.inf' Finset.univ_nonempty fun j ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ I.dist i j :=
  rfl

lemma lb0_mem_distinctDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    lb0 I ∈ distinctDistances I := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i ↦ Finset.univ.inf' Finset.univ_nonempty (I.dist i)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (I.dist i₀)
  refine (mem_distinctDistances_iff I _).mpr ⟨i₀, j₀, ?_⟩
  rw [lb0_def, hi₀, hj₀]

lemma ub0_mem_distinctDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    ub0 I ∈ distinctDistances I := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ I.dist i j
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ I.dist i j₀)
  refine (mem_distinctDistances_iff I _).mpr ⟨i₀, j₀, ?_⟩
  rw [ub0_def, hj₀, hi₀]

/-- $LB_0 \le v^*(P)$ whenever $1 \le p$. -/
theorem lb0_le_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] (hp : 1 ≤ I.p) :
    lb0 I ≤ optRadius I := by
  obtain ⟨S, hS, _, hrad⟩ := exists_opt_facilitySet I hp
  rw [← hrad, lb0_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hle_client : Finset.univ.inf' Finset.univ_nonempty (I.dist i) ≤ clientDist I S hS i := by
    rw [clientDist_def]
    exact Finset.le_inf' hS _ fun j _ ↦ Finset.inf'_le (I.dist i) (Finset.mem_univ j)
  exact hle_client.trans (Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i))

/-- $v^*(P) \le UB_0$ whenever $1 \le p$. -/
theorem optRadius_le_ub0 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] (hp : 1 ≤ I.p) :
    optRadius I ≤ ub0 I := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ I.dist i j
  rw [ub0_def, hj₀]
  have hcard : ({j₀} : Finset κ).card ≤ I.p := by simpa using hp
  have hrad : radius I {j₀} (Finset.singleton_nonempty j₀) =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ I.dist i j₀ := by
    rw [radius_def]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    rw [clientDist_def, Finset.inf'_singleton]
  rw [← hrad]
  exact optRadius_le_radius I {j₀} (Finset.singleton_nonempty j₀) hcard

/-! ### Distance Clamping -/

/-- Distance matrix obtained by replacing $d_{ij} < lb$ with $lb$ and $d_{ij} > ub$ with
$ub + 1$. -/
noncomputable def clampDistances (I : PCenterInstance ι κ) (lb ub : ℝ) : PCenterInstance ι κ where
  dist i j :=
    if I.dist i j < lb then lb
    else if ub < I.dist i j then ub + 1
    else I.dist i j
  p := I.p

@[simp]
lemma clampDistances_dist (I : PCenterInstance ι κ) (lb ub : ℝ) (i : ι) (j : κ) :
    (clampDistances I lb ub).dist i j =
      if I.dist i j < lb then lb
      else if ub < I.dist i j then ub + 1
      else I.dist i j :=
  rfl

@[simp]
lemma clampDistances_p (I : PCenterInstance ι κ) (lb ub : ℝ) :
    (clampDistances I lb ub).p = I.p :=
  rfl

lemma clampDistances_dist_eq_of_le_ub {I : PCenterInstance ι κ} {lb ub : ℝ}
    (_hlbu : lb ≤ ub) {i : ι} {j : κ} (hij : I.dist i j ≤ ub) :
    (clampDistances I lb ub).dist i j = max lb (I.dist i j) := by
  rw [clampDistances_dist]
  split_ifs with h1 h2
  · exact (max_eq_left h1.le).symm
  · linarith
  · exact (max_eq_right (not_lt.mp h1)).symm

lemma clampDistances_dist_ge_lb {I : PCenterInstance ι κ} {lb ub : ℝ}
    (_hlbu : lb ≤ ub) (i : ι) (j : κ) :
    lb ≤ (clampDistances I lb ub).dist i j := by
  rw [clampDistances_dist]
  split_ifs with h1 h2
  · exact le_rfl
  · linarith
  · exact not_lt.mp h1

/-- Replacing $d_{ij} < lb$ by $lb$ and $d_{ij} > ub$ by $ub + 1$ preserves the optimal radius
whenever $lb \le v^*(P) \le ub$. -/
theorem optRadius_clampDistances_eq (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb ub : ℝ} (hlb : lb ≤ optRadius I) (hub : optRadius I ≤ ub) :
    optRadius (clampDistances I lb ub) = optRadius I := by
  let I' := clampDistances I lb ub
  have hlbu : lb ≤ ub := hlb.trans hub
  have hradius_le_ub : ∀ (S : Finset κ) (hS : S.Nonempty),
      radius I S hS ≤ ub → radius I' S hS = max lb (radius I S hS) := by
    intro S hS hrad_ub
    have hclient : ∀ i : ι, clientDist I' S hS i = max lb (clientDist I S hS i) := by
      intro i
      have hci_ub : clientDist I S hS i ≤ ub :=
        (Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)).trans hrad_ub
      obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
      rw [← clientDist_def I S hS i] at hj₀
      apply le_antisymm
      · have hd_ub : I.dist i j₀ ≤ ub := by rw [← hj₀]; exact hci_ub
        rw [clientDist_def]
        calc
          S.inf' hS (I'.dist i) ≤ I'.dist i j₀ := Finset.inf'_le (I'.dist i) hj₀S
          _ = max lb (I.dist i j₀) := clampDistances_dist_eq_of_le_ub hlbu hd_ub
          _ = max lb (clientDist I S hS i) := by rw [hj₀]
      · rw [clientDist_def]
        refine max_le ?_ ?_
        · refine Finset.le_inf' hS _ fun j _ ↦ clampDistances_dist_ge_lb hlbu i j
        · refine Finset.le_inf' hS _ fun j hjS ↦ ?_
          by_cases hjub : I.dist i j ≤ ub
          · rw [clampDistances_dist_eq_of_le_ub hlbu hjub]
            exact (Finset.inf'_le (I.dist i) hjS).trans (le_max_right _ _)
          · push Not at hjub
            have hgt : I'.dist i j = ub + 1 := by
              rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
                ite_eq_left_iff.mpr (by intro h; exact absurd hjub h)]
            rw [hgt]
            rw [clientDist_def] at hci_ub
            linarith
    rw [radius_def, radius_def]
    simp_rw [hclient]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact max_le (le_max_left _ _)
        ((Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)).trans (le_max_right _ _))
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine max_le ?_ ?_
      · exact (le_max_left _ _).trans
          (Finset.le_sup' (fun i ↦ max lb (clientDist I S hS i)) (Finset.mem_univ i₀))
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        exact (le_max_right _ _).trans
          (Finset.le_sup' (fun i ↦ max lb (clientDist I S hS i)) (Finset.mem_univ i))
  apply le_antisymm
  · obtain ⟨S, hS, hcard, hrad⟩ := exists_opt_facilitySet I hp
    have hrad_ub : radius I S hS ≤ ub := hrad ▸ hub
    have hrad' : radius I' S hS = optRadius I := by
      rw [hradius_le_ub S hS hrad_ub, hrad, max_eq_right hlb]
    rw [← hrad']
    exact optRadius_le_radius I' S hS hcard
  · obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
    have hopt_le : optRadius I ≤ optRadius I' := by
      rw [optRadius_def I']
      refine le_csInf ⟨radius I' S₀ hS₀, ⟨S₀, hS₀, hcard₀, rfl⟩⟩ ?_
      rintro _ ⟨S, hS, hcard, rfl⟩
      by_cases hrad_ub : radius I S hS ≤ ub
      · rw [hradius_le_ub S hS hrad_ub]
        exact (optRadius_le_radius I S hS hcard).trans (le_max_right _ _)
      · push Not at hrad_ub
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (clientDist I S hS)
        rw [← radius_def] at hi₀
        have hall_gt : ∀ j ∈ S, ub < I.dist i₀ j := by
          intro j hjS
          have h1 : ub < clientDist I S hS i₀ := by rw [← hi₀]; exact hrad_ub
          rw [clientDist_def] at h1
          exact h1.trans_le (Finset.inf'_le (I.dist i₀) hjS)
        have hclient' : ub + 1 ≤ clientDist I' S hS i₀ := by
          rw [clientDist_def]
          refine Finset.le_inf' hS _ fun j hjS ↦ ?_
          have hgt := hall_gt j hjS
          rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
            ite_eq_left_iff.mpr (by intro h; exact absurd hgt h)]
        have hrad' : ub + 1 ≤ radius I' S hS :=
          hclient'.trans (Finset.le_sup' (clientDist I' S hS) (Finset.mem_univ i₀))
        linarith
    exact hopt_le

/-- Every distinct distance of `clampDistances I lb ub` lies either in
$\{d \in \text{distinctDistances } I \mid lb \le d \le ub\}$ or in $\{lb, ub + 1\}$. -/
theorem distinctDistances_clampDistances_subset (I : PCenterInstance ι κ) (lb ub : ℝ) :
    distinctDistances (clampDistances I lb ub) ⊆
      (distinctDistances I).filter (fun d ↦ lb ≤ d ∧ d ≤ ub) ∪ {lb, ub + 1} := by
  classical
  intro d hd
  obtain ⟨i, j, hij⟩ := (mem_distinctDistances_iff _ d).mp hd
  rw [clampDistances_dist] at hij
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  split_ifs at hij with h1 h2
  · exact Or.inr (Or.inl hij.symm)
  · exact Or.inr (Or.inr hij.symm)
  · refine Or.inl ⟨(mem_distinctDistances_iff I d).mpr ⟨i, j, hij⟩, ?_, ?_⟩
    · rw [← hij]; exact not_lt.mp h1
    · rw [← hij]; exact not_lt.mp h2

/-- Clamping distances to $[lb, ub]$ bounds the number of distinct distances by
$|\{d \in D \mid lb \le d \le ub\}| + 2$. -/
theorem card_distinctDistances_clampDistances_le (I : PCenterInstance ι κ) (lb ub : ℝ) :
    (distinctDistances (clampDistances I lb ub)).card ≤
      ((distinctDistances I).filter (fun d ↦ lb ≤ d ∧ d ≤ ub)).card + 2 := by
  classical
  calc
    (distinctDistances (clampDistances I lb ub)).card
        ≤ ((distinctDistances I).filter (fun d ↦ lb ≤ d ∧ d ≤ ub) ∪ {lb, ub + 1}).card :=
          Finset.card_le_card (distinctDistances_clampDistances_subset I lb ub)
    _ ≤ ((distinctDistances I).filter (fun d ↦ lb ≤ d ∧ d ≤ ub)).card +
          ({lb, ub + 1} : Finset ℝ).card := Finset.card_union_le _ _
    _ ≤ ((distinctDistances I).filter (fun d ↦ lb ≤ d ∧ d ≤ ub)).card + 2 := by
          have h2 : ({lb, ub + 1} : Finset ℝ).card ≤ 2 :=
            (Finset.card_insert_le lb {ub + 1}).trans (by simp)
          omega

/-! ### Dominated Facility and Dominated Client Reduction Rules -/

/-- A facility site `a` is dominated when some distinct facility site `b ≠ a` is at least as
close to every client: $d_{ib} \le d_{ia}$ for all $i \in \mathcal{N}$. -/
def IsDominatedFacility (I : PCenterInstance ι κ) (a : κ) : Prop :=
  ∃ b : κ, b ≠ a ∧ ∀ i : ι, I.dist i b ≤ I.dist i a

lemma isDominatedFacility_iff (I : PCenterInstance ι κ) (a : κ) :
    IsDominatedFacility I a ↔ ∃ b : κ, b ≠ a ∧ ∀ i : ι, I.dist i b ≤ I.dist i a :=
  Iff.rfl

/-- Instance obtained by removing facility site `a` from `I`. -/
def removeFacility (I : PCenterInstance ι κ) [DecidableEq κ] (a : κ) :
    PCenterInstance ι {j : κ // j ≠ a} where
  dist i j := I.dist i j.1
  p := I.p

@[simp]
lemma removeFacility_dist (I : PCenterInstance ι κ) [DecidableEq κ] (a : κ)
    (i : ι) (j : {j : κ // j ≠ a}) :
    (removeFacility I a).dist i j = I.dist i j.1 :=
  rfl

@[simp]
lemma removeFacility_p (I : PCenterInstance ι κ) [DecidableEq κ] (a : κ) :
    (removeFacility I a).p = I.p :=
  rfl

/-- Removing a dominated facility preserves the optimal $p$-center radius. -/
theorem optRadius_removeFacility_eq (I : PCenterInstance ι κ) [DecidableEq κ] [Nonempty ι]
    (hp : 1 ≤ I.p) {a : κ} (hdom : IsDominatedFacility I a) :
    optRadius (removeFacility I a) = optRadius I := by
  obtain ⟨b, hba, hb_le⟩ := hdom
  let I' := removeFacility I a
  let _ : Nonempty {j : κ // j ≠ a} := ⟨⟨b, hba⟩⟩
  let _ : Nonempty κ := ⟨a⟩
  let valEmb : {j : κ // j ≠ a} ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
  apply le_antisymm
  · obtain ⟨S, hS, hcard, hrad⟩ := exists_opt_facilitySet I hp
    let S₁ : Finset κ := if a ∈ S then insert b (S.erase a) else S
    have ha_not_mem : a ∉ S₁ := by
      dsimp [S₁]
      split_ifs with ha
      · simp [hba.symm]
      · exact ha
    have hS₁ : S₁.Nonempty := by
      dsimp [S₁]
      split_ifs with ha
      · exact ⟨b, Finset.mem_insert_self b _⟩
      · exact hS
    have hS₁_card : S₁.card ≤ S.card := by
      dsimp [S₁]
      split_ifs with ha
      · calc
          (insert b (S.erase a)).card ≤ (S.erase a).card + 1 := Finset.card_insert_le _ _
          _ = S.card := Finset.card_erase_add_one ha
      · exact le_rfl
    let S' : Finset {j : κ // j ≠ a} := S₁.subtype (fun j ↦ j ≠ a)
    have hS'_map : S'.map valEmb = S₁ := by
      ext j
      simp only [S', valEmb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨fun hja ↦ ha_not_mem (hja ▸ hj), hj⟩⟩
    have hS' : S'.Nonempty := by
      obtain ⟨j, hj⟩ := hS₁
      exact ⟨⟨j, fun hja ↦ ha_not_mem (hja ▸ hj)⟩, Finset.mem_subtype.mpr hj⟩
    have hS'_card : S'.card ≤ I'.p := by
      calc
        S'.card = (S'.map valEmb).card := (Finset.card_map valEmb).symm
        _ = S₁.card := by rw [hS'_map]
        _ ≤ S.card := hS₁_card
        _ ≤ I.p := hcard
    have hrad' : radius I' S' hS' ≤ radius I S hS := by
      rw [radius_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
      rw [← clientDist_def] at hj₀
      have hclient_le : clientDist I' S' hS' i ≤ clientDist I S hS i := by
        rw [hj₀, clientDist_def]
        by_cases hj₀a : j₀ = a
        · subst hj₀a
          have hbS' : ⟨b, hba⟩ ∈ S' := by
            refine Finset.mem_subtype.mpr ?_
            dsimp [S₁]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₀S h)]
            exact Finset.mem_insert_self b _
          exact (Finset.inf'_le (I'.dist i) hbS').trans (hb_le i)
        · have hj₀S' : ⟨j₀, hj₀a⟩ ∈ S' := by
            refine Finset.mem_subtype.mpr ?_
            dsimp [S₁]
            split_ifs with ha
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj₀a, hj₀S⟩)
            · exact hj₀S
          exact Finset.inf'_le (I'.dist i) hj₀S'
      exact hclient_le.trans (Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i))
    exact (optRadius_le_radius I' S' hS' hS'_card).trans (hrad'.trans hrad.le)
  · obtain ⟨S', hS', hcard', hrad'⟩ := exists_opt_facilitySet I' hp
    let S : Finset κ := S'.map valEmb
    have hS : S.Nonempty := hS'.map
    have hcard : S.card ≤ I.p := by
      rw [Finset.card_map]
      exact hcard'
    have hrad : radius I S hS = radius I' S' hS' := by
      rw [radius_def, radius_def]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      rw [clientDist_def, clientDist_def, Finset.inf'_map]
      rfl
    rw [← hrad', ← hrad]
    exact optRadius_le_radius I S hS hcard

/-- A client `a` is dominated when some distinct client `b ≠ a` is at least as far from every
facility site: $d_{aj} \le d_{bj}$ for all $j \in \mathcal{M}$. -/
def IsDominatedClient (I : PCenterInstance ι κ) (a : ι) : Prop :=
  ∃ b : ι, b ≠ a ∧ ∀ j : κ, I.dist a j ≤ I.dist b j

lemma isDominatedClient_iff (I : PCenterInstance ι κ) (a : ι) :
    IsDominatedClient I a ↔ ∃ b : ι, b ≠ a ∧ ∀ j : κ, I.dist a j ≤ I.dist b j :=
  Iff.rfl

/-- Instance obtained by removing client `a` from `I`. -/
def removeClient (I : PCenterInstance ι κ) [DecidableEq ι] (a : ι) :
    PCenterInstance {i : ι // i ≠ a} κ where
  dist i j := I.dist i.1 j
  p := I.p

@[simp]
lemma removeClient_dist (I : PCenterInstance ι κ) [DecidableEq ι] (a : ι)
    (i : {i : ι // i ≠ a}) (j : κ) :
    (removeClient I a).dist i j = I.dist i.1 j :=
  rfl

@[simp]
lemma removeClient_p (I : PCenterInstance ι κ) [DecidableEq ι] (a : ι) :
    (removeClient I a).p = I.p :=
  rfl

/-- Removing a dominated client preserves the optimal $p$-center radius. -/
theorem optRadius_removeClient_eq (I : PCenterInstance ι κ) [DecidableEq ι] [Nonempty ι]
    {a : ι} (hdom : IsDominatedClient I a) :
    have : Nonempty {i : ι // i ≠ a} := ⟨⟨hdom.choose, hdom.choose_spec.1⟩⟩
    optRadius (removeClient I a) = optRadius I := by
  obtain ⟨b, hba, hb_ge⟩ := hdom
  let I' := removeClient I a
  have : Nonempty {i : ι // i ≠ a} := ⟨⟨b, hba⟩⟩
  have hrad_eq : ∀ (S : Finset κ) (hS : S.Nonempty), radius I' S hS = radius I S hS := by
    intro S hS
    apply le_antisymm
    · rw [radius_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i.1)
    · rw [radius_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      by_cases hia : i = a
      · rw [hia]
        obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hS (I.dist b)
        rw [← clientDist_def] at hj₀
        have hle_b : clientDist I S hS a ≤ clientDist I' S hS ⟨b, hba⟩ := by
          rw [clientDist_def]
          calc
            S.inf' hS (I.dist a) ≤ I.dist a j₀ := Finset.inf'_le (I.dist a) hj₀S
            _ ≤ I.dist b j₀ := hb_ge j₀
            _ = clientDist I S hS b := hj₀.symm
        exact hle_b.trans (Finset.le_sup' (clientDist I' S hS) (Finset.mem_univ ⟨b, hba⟩))
      · exact Finset.le_sup' (clientDist I' S hS) (Finset.mem_univ ⟨i, hia⟩)
  have hfeas : feasibleRadii I' = feasibleRadii I := by
    ext r
    simp only [feasibleRadii_def, Set.mem_ofPred_eq, hrad_eq, I', removeClient_p]
  dsimp only
  rw [optRadius_def, optRadius_def, hfeas]

/-! ### Next-Distance Rounding -/

/-- Smallest distinct distance $D^k$ of `I` satisfying $v \le D^k$ (defaulting to $v$ if $v$
exceeds all pairwise distances of `I`). -/
noncomputable def roundUpToDist (I : PCenterInstance ι κ) (v : ℝ) : ℝ := by
  classical
  exact
    let S := (distinctDistances I).filter (fun d ↦ v ≤ d)
    if hS : S.Nonempty then S.min' hS else v

lemma roundUpToDist_def (I : PCenterInstance ι κ) (v : ℝ) :
    roundUpToDist I v =
      let S := @Finset.filter ℝ (fun d ↦ v ≤ d) (Classical.decPred _) (distinctDistances I)
      if hS : S.Nonempty then S.min' hS else v :=
  rfl

lemma le_roundUpToDist (I : PCenterInstance ι κ) (v : ℝ) :
    v ≤ roundUpToDist I v := by
  dsimp [roundUpToDist]
  split_ifs with hS
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  · exact le_rfl

lemma roundUpToDist_mem_distinctDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {v : ℝ} (hv : v ≤ sortedDist I (Fin.last (numDistinctSteps I))) :
    roundUpToDist I v ∈ distinctDistances I := by
  dsimp [roundUpToDist]
  split_ifs with hS
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1
  · exfalso
    apply hS
    exact ⟨sortedDist I (Fin.last (numDistinctSteps I)),
      Finset.mem_filter.mpr ⟨sortedDist_mem I _, hv⟩⟩

lemma roundUpToDist_le_of_mem_of_le (I : PCenterInstance ι κ) {v d : ℝ}
    (hd : d ∈ distinctDistances I) (hvd : v ≤ d) :
    roundUpToDist I v ≤ d := by
  dsimp [roundUpToDist]
  split_ifs with hS
  · exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hd, hvd⟩)
  · exfalso
    apply hS
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hvd⟩⟩

lemma roundUpToDist_eq_self_of_mem (I : PCenterInstance ι κ) {v : ℝ}
    (hv : v ∈ distinctDistances I) :
    roundUpToDist I v = v :=
  le_antisymm (roundUpToDist_le_of_mem_of_le I hv le_rfl) (le_roundUpToDist I v)

/-- Any valid lower bound $v \le v^*(P)$ rounds up to a valid distinct-distance lower bound
`roundUpToDist I v ≤ v^*(P)`. -/
theorem roundUpToDist_le_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {v : ℝ} (hv : v ≤ optRadius I) :
    roundUpToDist I v ≤ optRadius I := by
  obtain ⟨m, hm⟩ := optRadius_mem_range_sortedDist I hp
  refine roundUpToDist_le_of_mem_of_le I ?_ hv
  rw [← hm]
  exact sortedDist_mem I m

/-- Whenever $v \le D^K$ is not already one of the distinct distances of `I`, rounding up yields a
strictly larger lower bound $v < \text{roundUpToDist } I\ v$. -/
theorem lt_roundUpToDist_of_not_mem (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {v : ℝ} (hnotmem : v ∉ distinctDistances I)
    (hv : v ≤ sortedDist I (Fin.last (numDistinctSteps I))) :
    v < roundUpToDist I v := by
  refine lt_of_le_of_ne (le_roundUpToDist I v) fun heq ↦ hnotmem ?_
  rw [heq]
  exact roundUpToDist_mem_distinctDistances I hv

/-! ### Step 1 Iterative LP Lifting and Two-Step Algorithm -/

/-- One outer Step 1 lower-bound lifting iteration on `I` with upper bound `ub`: solves the LP
relaxation of $(P_2)$ on `clampDistances I lb ub` and rounds up to the next distinct distance of
`I`. -/
noncomputable def step1Iter (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb : ℝ) : ℝ :=
  roundUpToDist I (optValP2LP (clampDistances I lb ub))

/-- `n` outer iterations of Step 1 lower-bound lifting starting from `lb_init`. -/
noncomputable def step1Bound (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb_init : ℝ) (n : ℕ) : ℝ :=
  (step1Iter I ub)^[n] lb_init

/-- Two-step resolution algorithm instantiated with formulation $(P_2)$: Step 1 lifts $LB_0$
over `numDistinctSteps I + 1` outer iterations, and Step 2 solves $(P_2)$ on the bound-tightened
instance. -/
noncomputable def twoStepAlgorithm (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  let lbStar := step1Bound I (ub0 I) (lb0 I) (numDistinctSteps I + 1)
  optValP2 (clampDistances I lbStar (ub0 I))

lemma step1Iter_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] (ub lb : ℝ) :
    step1Iter I ub lb = roundUpToDist I (optValP2LP (clampDistances I lb ub)) :=
  rfl

lemma step1Bound_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb_init : ℝ) (n : ℕ) :
    step1Bound I ub lb_init n = (step1Iter I ub)^[n] lb_init :=
  rfl

lemma step1Bound_succ (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb_init : ℝ) (n : ℕ) :
    step1Bound I ub lb_init (n + 1) = step1Iter I ub (step1Bound I ub lb_init n) := by
  rw [step1Bound_def, Function.iterate_succ_apply', ← step1Bound_def]

lemma twoStepAlgorithm_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    twoStepAlgorithm I =
      optValP2 (clampDistances I (step1Bound I (ub0 I) (lb0 I) (numDistinctSteps I + 1)) (ub0 I)) :=
  rfl

lemma optValP2LP_clampDistances_le_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb ub : ℝ} (hlb : lb ≤ optRadius I) (hub : optRadius I ≤ ub) :
    optValP2LP (clampDistances I lb ub) ≤ optRadius I := by
  let I' := clampDistances I lb ub
  calc
    optValP2LP I' ≤ optValP2 I' := optValP2LP_le_optValP2 I' hp
    _ = optRadius I' := optValP2_eq_optRadius I' hp
    _ = optRadius I := optRadius_clampDistances_eq I hp hlb hub

lemma sortedDist_zero_clampDistances_eq (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {lb ub : ℝ} (hlb_mem : lb ∈ distinctDistances I) (hlbu : lb ≤ ub) :
    sortedDist (clampDistances I lb ub) 0 = lb := by
  let I' := clampDistances I lb ub
  obtain ⟨i₀, j₀, hij₀⟩ := (mem_distinctDistances_iff I lb).mp hlb_mem
  have hij₀' : I'.dist i₀ j₀ = lb := by
    rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith), hij₀]
  apply le_antisymm
  · calc
      sortedDist I' 0 ≤ I'.dist i₀ j₀ := sortedDist_zero_le I' i₀ j₀
      _ = lb := hij₀'
  · obtain ⟨i₁, j₁, hij₁'⟩ := (mem_distinctDistances_iff I' _).mp (sortedDist_mem I' 0)
    calc
      lb ≤ I'.dist i₁ j₁ := clampDistances_dist_ge_lb hlbu i₁ j₁
      _ = sortedDist I' 0 := hij₁'

lemma le_optValP2LP_clampDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb ub : ℝ} (hlb_mem : lb ∈ distinctDistances I) (hlbu : lb ≤ ub) :
    lb ≤ optValP2LP (clampDistances I lb ub) := by
  let I' := clampDistances I lb ub
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I' hp
  obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2_of_facilitySet I' hS₀ hcard₀
  calc
    lb = sortedDist I' 0 := (sortedDist_zero_clampDistances_eq I hlb_mem hlbu).symm
    _ ≤ optValP2LP I' := by
      rw [optValP2LP_def]
      refine le_csInf ⟨objP2 I' sol₀, ⟨sol₀, hfeas₀.1, rfl⟩⟩ ?_
      rintro _ ⟨sol, hlp, rfl⟩
      exact objP2_ge_sortedDist_zero I' hlp

lemma step1Iter_mem_and_le_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb ub : ℝ} (hlb : lb ≤ optRadius I) (hub : optRadius I ≤ ub) :
    step1Iter I ub lb ∈ distinctDistances I ∧ step1Iter I ub lb ≤ optRadius I := by
  have hlp_le : optValP2LP (clampDistances I lb ub) ≤ optRadius I :=
    optValP2LP_clampDistances_le_optRadius I hp hlb hub
  have hle_opt : step1Iter I ub lb ≤ optRadius I :=
    roundUpToDist_le_optRadius I hp hlp_le
  obtain ⟨m, hm⟩ := optRadius_mem_range_sortedDist I hp
  have hle_last : optValP2LP (clampDistances I lb ub) ≤
      sortedDist I (Fin.last (numDistinctSteps I)) := by
    refine hlp_le.trans ?_
    rw [← hm]
    exact (sortedDist I).monotone (Fin.le_last m)
  exact ⟨roundUpToDist_mem_distinctDistances I hle_last, hle_opt⟩

/-- Step 1 preserves the lower-bound invariant `step1Bound I ub lb_init n ≤ optRadius I` across
all outer iterations. -/
theorem step1Bound_le_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb_init ub : ℝ} (hlb : lb_init ≤ optRadius I) (hub : optRadius I ≤ ub)
    (n : ℕ) :
    step1Bound I ub lb_init n ≤ optRadius I := by
  induction n with
  | zero => exact hlb
  | succ n ih =>
    rw [step1Bound_succ]
    exact (step1Iter_mem_and_le_optRadius I hp ih hub).2

lemma step1Bound_mem_distinctDistances (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb_init ub : ℝ} (hlb_mem : lb_init ∈ distinctDistances I)
    (hlb : lb_init ≤ optRadius I) (hub : optRadius I ≤ ub) (n : ℕ) :
    step1Bound I ub lb_init n ∈ distinctDistances I := by
  cases n with
  | zero => exact hlb_mem
  | succ n =>
    have hprev := step1Bound_le_optRadius I hp hlb hub n
    rw [step1Bound_succ]
    exact (step1Iter_mem_and_le_optRadius I hp hprev hub).1

lemma step1Bound_mono (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb_init ub : ℝ} (hlb_mem : lb_init ∈ distinctDistances I)
    (hlb : lb_init ≤ optRadius I) (hub : optRadius I ≤ ub) {m n : ℕ} (hmn : m ≤ n) :
    step1Bound I ub lb_init m ≤ step1Bound I ub lb_init n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    have hk_mem := step1Bound_mem_distinctDistances I hp hlb_mem hlb hub k
    have hk_le := step1Bound_le_optRadius I hp hlb hub k
    rw [step1Bound_succ, step1Iter_def]
    exact (le_optValP2LP_clampDistances I hp hk_mem (hk_le.trans hub)).trans
      (le_roundUpToDist I _)

/-- Step 1 reaches a fixed point in at most `numDistinctSteps I + 1` outer iterations. -/
theorem step1Bound_terminates (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb_init ub : ℝ} (hlb_mem : lb_init ∈ distinctDistances I)
    (hlb : lb_init ≤ optRadius I) (hub : optRadius I ≤ ub) :
    step1Iter I ub (step1Bound I ub lb_init (numDistinctSteps I + 1)) =
      step1Bound I ub lb_init (numDistinctSteps I + 1) := by
  classical
  let b : ℕ → ℝ := step1Bound I ub lb_init
  have hfixed_persist : ∀ n, b (n + 1) = b n →
      ∀ k, b (n + k) = b n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : b (n + (k + 1)) = step1Iter I ub (b (n + k)) := by
        rw [← Nat.add_assoc]
        exact step1Bound_succ I ub lb_init (n + k)
      rw [hsucc, ih, ← step1Bound_succ]
      exact hn
  suffices hex : ∃ n < numDistinctSteps I + 1, b (n + 1) = b n by
    obtain ⟨n, hn, heq⟩ := hex
    have hk1 : numDistinctSteps I + 1 = n + (numDistinctSteps I + 1 - n) := by omega
    have hk2 : numDistinctSteps I + 2 = n + (numDistinctSteps I + 2 - n) := by omega
    have h1 : b (numDistinctSteps I + 1) = b n := by rw [hk1]; exact hfixed_persist n heq _
    have h2 : b (numDistinctSteps I + 2) = b n := by rw [hk2]; exact hfixed_persist n heq _
    calc
      step1Iter I ub (b (numDistinctSteps I + 1)) = b (numDistinctSteps I + 2) :=
        (step1Bound_succ I ub lb_init (numDistinctSteps I + 1)).symm
      _ = b (numDistinctSteps I + 1) := by rw [h1, h2]
  by_contra hall
  push Not at hall
  have hstrict : StrictMono (fun i : Fin (numDistinctSteps I + 2) ↦ b i.val) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have hle : b i.castSucc.val ≤ b i.succ.val :=
      step1Bound_mono I hp hlb_mem hlb hub (Nat.le_succ i.val)
    exact lt_of_le_of_ne hle (Ne.symm (hall i.val i.isLt))
  let img : Finset ℝ := Finset.univ.image (fun i : Fin (numDistinctSteps I + 2) ↦ b i.val)
  have hsub : img ⊆ distinctDistances I := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact step1Bound_mem_distinctDistances I hp hlb_mem hlb hub i.val
  have hcard : img.card ≤ (distinctDistances I).card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin,
    ← numDistinctSteps_add_one I] at hcard
  omega

/-- Step 2 solving $(P_2)$ on the bound-tightened instance yields the exact optimal radius
$v^*(P)$. -/
theorem twoStepAlgorithm_exact (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    twoStepAlgorithm I = optRadius I := by
  rw [twoStepAlgorithm_def]
  have hlb : step1Bound I (ub0 I) (lb0 I) (numDistinctSteps I + 1) ≤ optRadius I :=
    step1Bound_le_optRadius I hp (lb0_le_optRadius I hp) (optRadius_le_ub0 I hp) _
  rw [optValP2_eq_optRadius (clampDistances I _ _) hp,
    optRadius_clampDistances_eq I hp hlb (optRadius_le_ub0 I hp)]

/-! ### Equivalence with Elloumi–Labbé–Pochet's $LB^*$ -/

/-- Fractional set-covering LP feasibility at radius threshold `r`: every client `i` is covered
to total weight at least `1` by facilities within distance `r`. -/
def IsFeasibleSetCoverLP (I : PCenterInstance ι κ) (r : ℝ) (y : κ → ℝ) : Prop := by
  classical
  exact
    (∀ j : κ, 0 ≤ y j ∧ y j ≤ 1) ∧
    (∀ i : ι, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ r), y j)

/-- Optimal value of the fractional set-covering LP at radius `r`. -/
noncomputable def optValSetCoverLP (I : PCenterInstance ι κ) (r : ℝ) : ℝ :=
  sInf {v | ∃ y : κ → ℝ, IsFeasibleSetCoverLP I r y ∧ ∑ j : κ, y j = v}

/-- Predicate asserting that the fractional set-covering LP at radius `r` is feasible and has
optimal value at most `I.p`. -/
def IsSetCoverLPFeasibleWithinBudget (I : PCenterInstance ι κ) (r : ℝ) : Prop :=
  (∃ y : κ → ℝ, IsFeasibleSetCoverLP I r y) ∧ optValSetCoverLP I r ≤ (I.p : ℝ)

/-- Elloumi–Labbé–Pochet's lower bound $LB^*$: the smallest distinct distance $D^k$ for which
the fractional set-covering LP at radius $D^k$ is feasible with optimal value at most $p$. -/
noncomputable def elloumiLBStar (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ := by
  classical
  exact
    let S := (distinctDistances I).filter (fun d ↦ IsSetCoverLPFeasibleWithinBudget I d)
    if hS : S.Nonempty then S.min' hS else lb0 I

lemma isFeasibleSetCoverLP_iff (I : PCenterInstance ι κ) (r : ℝ) (y : κ → ℝ) :
    IsFeasibleSetCoverLP I r y ↔
      (∀ j : κ, 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ i : ι, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ r), y j) := by
  classical
  simp [IsFeasibleSetCoverLP]

lemma optValSetCoverLP_def (I : PCenterInstance ι κ) (r : ℝ) :
    optValSetCoverLP I r =
      sInf {v | ∃ y : κ → ℝ, IsFeasibleSetCoverLP I r y ∧ ∑ j : κ, y j = v} :=
  rfl

lemma isSetCoverLPFeasibleWithinBudget_iff (I : PCenterInstance ι κ) (r : ℝ) :
    IsSetCoverLPFeasibleWithinBudget I r ↔
      (∃ y : κ → ℝ, IsFeasibleSetCoverLP I r y) ∧ optValSetCoverLP I r ≤ (I.p : ℝ) :=
  Iff.rfl

lemma elloumiLBStar_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    elloumiLBStar I =
      let S := @Finset.filter ℝ (fun d ↦ IsSetCoverLPFeasibleWithinBudget I d)
        (Classical.decPred _) (distinctDistances I)
      if hS : S.Nonempty then S.min' hS else lb0 I :=
  rfl

lemma isSetCoverLPFeasibleWithinBudget_optRadius (I : PCenterInstance ι κ)
    [Nonempty ι] [Nonempty κ] (hp : 1 ≤ I.p) :
    IsSetCoverLPFeasibleWithinBudget I (optRadius I) := by
  classical
  obtain ⟨S, hS, hcard, hrad⟩ := exists_opt_facilitySet I hp
  let y : κ → ℝ := fun j ↦ if j ∈ S then 1 else 0
  have hfeas : IsFeasibleSetCoverLP I (optRadius I) y := by
    rw [isFeasibleSetCoverLP_iff]
    refine ⟨fun j ↦ by dsimp [y]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
    rw [← clientDist_def] at hj₀
    have hd : I.dist i j₀ ≤ optRadius I := by
      rw [← hrad, ← hj₀]
      exact Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ optRadius I) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hd⟩
    have hyj₀ : y j₀ = 1 := by simp [y, hj₀S]
    rw [← hyj₀]
    refine Finset.single_le_sum (fun j _ ↦ ?_) hj₀_mem
    dsimp [y]; split_ifs <;> norm_num
  have hsum : ∑ j : κ, y j ≤ (I.p : ℝ) := by
    simp only [y, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast hcard
  refine ⟨⟨y, hfeas⟩, ?_⟩
  rw [optValSetCoverLP_def]
  have hbdd :
      BddBelow {v | ∃ y : κ → ℝ, IsFeasibleSetCoverLP I (optRadius I) y ∧ ∑ j : κ, y j = v} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    rw [isFeasibleSetCoverLP_iff] at hy'
    exact Finset.sum_nonneg fun j _ ↦ (hy'.1 j).1
  exact (csInf_le hbdd ⟨y, hfeas, rfl⟩).trans hsum

lemma lb0_le_of_isFeasibleSetCoverLP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {r : ℝ} {y : κ → ℝ} (hy : IsFeasibleSetCoverLP I r y) :
    lb0 I ≤ r := by
  classical
  rw [isFeasibleSetCoverLP_iff] at hy
  rw [lb0_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hsum := hy.2 i
  have hex : ∃ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ r), y j ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hsum
    linarith
  obtain ⟨j₀, hj₀, _⟩ := hex
  have hd : I.dist i j₀ ≤ r := (Finset.mem_filter.mp hj₀).2
  exact (Finset.inf'_le (I.dist i) (Finset.mem_univ j₀)).trans hd

lemma optValP2LP_clampDistances_le_of_setCover (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {lb ub d : ℝ} (hd_mem : d ∈ distinctDistances I)
    (hlbd : lb ≤ d) (hdub : d ≤ ub)
    (hsc : IsSetCoverLPFeasibleWithinBudget I d) :
    optValP2LP (clampDistances I lb ub) ≤ d := by
  classical
  let I' := clampDistances I lb ub
  have hlbu : lb ≤ ub := hlbd.trans hdub
  have hd_mem' : d ∈ distinctDistances I' := by
    obtain ⟨i₀, j₀, hij₀⟩ := (mem_distinctDistances_iff I d).mp hd_mem
    refine (mem_distinctDistances_iff I' d).mpr ⟨i₀, j₀, ?_⟩
    rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith), hij₀]
  obtain ⟨m', hm'⟩ : d ∈ Set.range (sortedDist I') := by
    rw [sortedDist_def, Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr hd_mem'
  have hbdd : BddBelow {r | ∃ sol, IsFeasibleP2LP I' sol ∧ objP2 I' sol = r} :=
    ⟨sortedDist I' 0, by rintro _ ⟨sol, hlp, rfl⟩; exact objP2_ge_sortedDist_zero I' hlp⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hp_pos : (0 : ℝ) < (I.p : ℝ) := by exact_mod_cast hp
  let δ : ℝ := ε / (max 1 (sortedDist I' (Fin.last (numDistinctSteps I')) - d))
  have hδ_pos : 0 < δ := div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨y₀, hy₀⟩ := hsc.1
  have hsc_ne : {v | ∃ y : κ → ℝ, IsFeasibleSetCoverLP I d y ∧ ∑ j : κ, y j = v}.Nonempty :=
    ⟨∑ j, y₀ j, ⟨y₀, hy₀, rfl⟩⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_sum⟩ :=
    exists_lt_of_csInf_lt hsc_ne
      (lt_of_le_of_lt hsc.2 (lt_add_of_pos_right _ hδ_pos))
  rw [isFeasibleSetCoverLP_iff] at hy
  let α : ℝ := (I.p : ℝ) / ((I.p : ℝ) + δ)
  have hα_pos : 0 < α := div_pos hp_pos (by linarith)
  have hα_le : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hα_sum : ∑ j : κ, α * y j ≤ (I.p : ℝ) := by
    rw [← Finset.mul_sum]
    calc
      α * ∑ j : κ, y j ≤ α * ((I.p : ℝ) + δ) := mul_le_mul_of_nonneg_left hy_sum.le hα_pos.le
      _ = (I.p : ℝ) := div_mul_cancel₀ _ (by linarith)
  let Nκ : ℝ := (Fintype.card κ : ℝ)
  have hNκ_pos : 0 < Nκ := Nat.cast_pos.mpr Fintype.card_pos
  let s₀ : ℝ := ∑ j : κ, α * y j
  let gap : ℝ := max 0 (1 - s₀)
  let y' : κ → ℝ := fun j ↦ α * y j + gap / Nκ
  have hy'_bounds : ∀ j : κ, 0 ≤ y' j ∧ y' j ≤ 1 := by
    intro j
    have hyj0 : 0 ≤ α * y j := mul_nonneg hα_pos.le (hy.1 j).1
    have hyj1 : α * y j ≤ 1 :=
      (mul_le_mul_of_nonneg_right hα_le (hy.1 j).1).trans (by linarith [(hy.1 j).2])
    refine ⟨add_nonneg hyj0 (div_nonneg (le_max_left _ _) hNκ_pos.le), ?_⟩
    dsimp [y', gap]
    rcases le_total 1 s₀ with hs | hs
    · rw [max_eq_left (sub_nonpos.mpr hs), zero_div, add_zero]
      exact hyj1
    · rw [max_eq_right (sub_nonneg.mpr hs)]
      have hterm : α * y j ≤ s₀ :=
        Finset.single_le_sum (fun j' _ ↦ mul_nonneg hα_pos.le (hy.1 j').1) (Finset.mem_univ j)
      have hNκ_ge_one : 1 ≤ Nκ := Nat.one_le_cast.mpr Fintype.card_pos
      have h1 : (1 - s₀) / Nκ ≤ 1 - s₀ := div_le_self (sub_nonneg.mpr hs) hNκ_ge_one
      linarith
  have hy'_sum_ge : 1 ≤ ∑ j : κ, y' j := by
    simp only [y', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : Nκ * (gap / Nκ) = gap := mul_div_cancel₀ _ hNκ_pos.ne'
    rw [hmul]
    dsimp [s₀, gap]
    rcases le_total 1 (∑ j : κ, α * y j) with hs | hs
    · exact hs.trans (le_add_of_nonneg_right (le_max_left _ _))
    · rw [max_eq_right (sub_nonneg.mpr hs)]
      linarith
  have hy'_sum_le : ∑ j : κ, y' j ≤ (I.p : ℝ) := by
    simp only [y', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : Nκ * (gap / Nκ) = gap := mul_div_cancel₀ _ hNκ_pos.ne'
    rw [hmul]
    dsimp [s₀, gap]
    rcases le_total 1 (∑ j : κ, α * y j) with hs | hs
    · rw [max_eq_left (sub_nonpos.mpr hs), add_zero]
      exact hα_sum
    · rw [max_eq_right (sub_nonneg.mpr hs)]
      have hp1 : (1 : ℝ) ≤ (I.p : ℝ) := by exact_mod_cast hp
      linarith
  let sol : P2Point κ (numDistinctSteps I') :=
    { y := y'
      z := fun k ↦ if d < sortedDist I' k.succ then 1 - α else 1 }
  have hsol_feas : IsFeasibleP2LP I' sol := by
    rw [isFeasibleP2LP_iff]
    refine ⟨hy'_bounds, fun k ↦ ?_, hy'_sum_ge, hy'_sum_le, fun i k ↦ ?_⟩
    · dsimp [sol]
      split_ifs <;> constructor <;> linarith
    · dsimp [sol]
      split_ifs with hdk
      · have hsub : Finset.univ.filter (fun j ↦ I.dist i j ≤ d) ⊆
            Finset.univ.filter (fun j ↦ I'.dist i j < sortedDist I' k.succ) := by
          intro j hj
          have hdij : I.dist i j ≤ d := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          rw [clampDistances_dist_eq_of_le_ub hlbu (hdij.trans hdub)]
          exact (max_le hlbd hdij).trans_lt hdk
        have hcov : α ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I'.dist i j < sortedDist I' k.succ),
            y' j := by
          calc
            α = α * 1 := (mul_one α).symm
            _ ≤ α * ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ d), y j :=
                mul_le_mul_of_nonneg_left (hy.2 i) hα_pos.le
            _ = ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ d), α * y j := Finset.mul_sum _ _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ d), y' j :=
                Finset.sum_le_sum fun j _ ↦
                  le_add_of_nonneg_right (div_nonneg (le_max_left _ _) hNκ_pos.le)
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I'.dist i j < sortedDist I' k.succ), y' j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hy'_bounds j).1
        linarith
      · have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I'.dist i j < sortedDist I' k.succ),
            y' j := Finset.sum_nonneg fun j _ ↦ (hy'_bounds j).1
        linarith
  have hobj_le : objP2 I' sol ≤ d + ε := by
    have hsplit :
        (∑ k : Fin (numDistinctSteps I'),
          (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k) =
        (∑ k : Fin (numDistinctSteps I'),
          (sortedDist I' k.succ - sortedDist I' k.castSucc)) -
        α * (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦ m'.val ≤ k.val),
          (sortedDist I' k.succ - sortedDist I' k.castSucc)) := by
      have hterm : ∀ k : Fin (numDistinctSteps I'),
          (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k =
          (sortedDist I' k.succ - sortedDist I' k.castSucc) -
          (if m'.val ≤ k.val then
            α * (sortedDist I' k.succ - sortedDist I' k.castSucc) else 0) := by
        intro k
        dsimp [sol]
        split_ifs with h1 h2 h2
        · ring
        · exfalso
          rw [← hm'] at h1
          have hlt : m' < k.succ := (sortedDist I').lt_iff_lt.mp h1
          exact h2 (Nat.lt_succ_iff.mp hlt)
        · exfalso
          apply h1
          rw [← hm']
          exact (sortedDist I').strictMono (Nat.lt_succ_iff.mpr h2)
        · ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
    have htot :
        sortedDist I' 0 +
          ∑ k : Fin (numDistinctSteps I'),
            (sortedDist I' k.succ - sortedDist I' k.castSucc) =
        sortedDist I' (Fin.last (numDistinctSteps I')) := by
      have hfull : Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦
          k.val < (Fin.last (numDistinctSteps I')).val) = Finset.univ := by
        ext k; simp [Fin.val_last]
      rw [← hfull]
      exact telescope_sortedDist I' (Fin.last (numDistinctSteps I'))
    have hlow :
        sortedDist I' 0 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦ k.val < m'.val),
            (sortedDist I' k.succ - sortedDist I' k.castSucc) = d := by
      rw [telescope_sortedDist I' m', hm']
    have hcomp :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦ k.val < m'.val),
          (sortedDist I' k.succ - sortedDist I' k.castSucc)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦ m'.val ≤ k.val),
          (sortedDist I' k.succ - sortedDist I' k.castSucc)) =
        ∑ k : Fin (numDistinctSteps I'),
          (sortedDist I' k.succ - sortedDist I' k.castSucc) := by
      simpa [not_lt] using
        (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun k : Fin (numDistinctSteps I') ↦ k.val < m'.val)
          (f := fun k : Fin (numDistinctSteps I') ↦
            sortedDist I' k.succ - sortedDist I' k.castSucc))
    have hhigh_eq :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I') ↦ m'.val ≤ k.val),
          (sortedDist I' k.succ - sortedDist I' k.castSucc)) =
        sortedDist I' (Fin.last (numDistinctSteps I')) - d := by
      linarith
    have hobj_eq : objP2 I' sol =
        d + (1 - α) * (sortedDist I' (Fin.last (numDistinctSteps I')) - d) := by
      rw [objP2_def, hsplit, hhigh_eq]
      linarith
    rw [hobj_eq]
    have h1mα : 1 - α ≤ δ := by
      have : 1 - α = δ / ((I.p : ℝ) + δ) := by
        dsimp [α]
        field_simp [show (I.p : ℝ) + δ ≠ 0 by linarith]
        ring
      rw [this]
      exact div_le_self hδ_pos.le (by linarith)
    have hdiff_nonneg : 0 ≤ sortedDist I' (Fin.last (numDistinctSteps I')) - d := by
      rw [← hm']
      have := (sortedDist I').monotone (Fin.le_last m')
      linarith
    have hdiff_le : sortedDist I' (Fin.last (numDistinctSteps I')) - d ≤
        max 1 (sortedDist I' (Fin.last (numDistinctSteps I')) - d) := le_max_right _ _
    have hM_pos : 0 < max 1 (sortedDist I' (Fin.last (numDistinctSteps I')) - d) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc
      d + (1 - α) * (sortedDist I' (Fin.last (numDistinctSteps I')) - d)
          ≤ d + δ * max 1 (sortedDist I' (Fin.last (numDistinctSteps I')) - d) := by
            gcongr
      _ = d + ε := by
            dsimp [δ]
            rw [div_mul_cancel₀ _ hM_pos.ne']
  rw [optValP2LP_def]
  exact (csInf_le hbdd ⟨sol, hsol_feas, rfl⟩).trans hobj_le

lemma isSetCoverLPFeasibleWithinBudget_of_step1FixedPoint (I : PCenterInstance ι κ)
    [Nonempty ι] [Nonempty κ] (hp : 1 ≤ I.p) {lb ub : ℝ}
    (hlb_mem : lb ∈ distinctDistances I) (hlb : lb ≤ optRadius I) (hub : optRadius I ≤ ub)
    (hfixed : step1Iter I ub lb = lb) :
    IsSetCoverLPFeasibleWithinBudget I lb := by
  classical
  by_cases hlb_opt : lb = optRadius I
  · rw [hlb_opt]
    exact isSetCoverLPFeasibleWithinBudget_optRadius I hp
  have hlb_lt : lb < optRadius I := lt_of_le_of_ne hlb hlb_opt
  let I' := clampDistances I lb ub
  have hlbu : lb ≤ ub := hlb.trans hub
  have hlp_eq : optValP2LP I' = lb := by
    apply le_antisymm
    · rw [← hfixed, step1Iter_def]
      exact le_roundUpToDist I _
    · exact le_optValP2LP_clampDistances I hp hlb_mem hlbu
  let Sgt : Finset ℝ := (distinctDistances I).filter (fun d ↦ lb < d)
  have hSgt_ne : Sgt.Nonempty := by
    obtain ⟨m, hm⟩ := optRadius_mem_range_sortedDist I hp
    refine ⟨optRadius I, Finset.mem_filter.mpr ⟨?_, hlb_lt⟩⟩
    rw [← hm]
    exact sortedDist_mem I m
  let d₁ : ℝ := Sgt.min' hSgt_ne
  have hd₁_mem : d₁ ∈ distinctDistances I := (Finset.mem_filter.mp (Finset.min'_mem _ hSgt_ne)).1
  have hd₁_gt : lb < d₁ := (Finset.mem_filter.mp (Finset.min'_mem _ hSgt_ne)).2
  have hd₁_le_opt : d₁ ≤ optRadius I := by
    obtain ⟨m, hm⟩ := optRadius_mem_range_sortedDist I hp
    refine Finset.min'_le _ (optRadius I) (Finset.mem_filter.mpr ⟨?_, hlb_lt⟩)
    rw [← hm]
    exact sortedDist_mem I m
  have hd₁_le_ub : d₁ ≤ ub := hd₁_le_opt.trans hub
  have hlb_mem' : lb ∈ distinctDistances I' := by
    obtain ⟨i₀, j₀, hij₀⟩ := (mem_distinctDistances_iff I lb).mp hlb_mem
    refine (mem_distinctDistances_iff I' lb).mpr ⟨i₀, j₀, ?_⟩
    rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith), hij₀]
  have hd₁_mem' : d₁ ∈ distinctDistances I' := by
    obtain ⟨i₀, j₀, hij₀⟩ := (mem_distinctDistances_iff I d₁).mp hd₁_mem
    refine (mem_distinctDistances_iff I' d₁).mpr ⟨i₀, j₀, ?_⟩
    rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith), hij₀]
  have hK'_pos : 0 < numDistinctSteps I' := by
    have hcard_ge : 2 ≤ (distinctDistances I').card := by
      have hsub : ({lb, d₁} : Finset ℝ) ⊆ distinctDistances I' := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hlb_mem'
        · exact hd₁_mem'
      calc
        2 = ({lb, d₁} : Finset ℝ).card := by rw [Finset.card_pair hd₁_gt.ne]
        _ ≤ (distinctDistances I').card := Finset.card_le_card hsub
    have hadd := numDistinctSteps_add_one I'
    omega
  let k₀ : Fin (numDistinctSteps I') := ⟨0, hK'_pos⟩
  have hk₀_succ : sortedDist I' k₀.succ = d₁ := by
    obtain ⟨m₁, hm₁⟩ : d₁ ∈ Set.range (sortedDist I') := by
      rw [sortedDist_def, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hd₁_mem'
    have hm₁_pos : 0 < m₁.val := by
      by_contra h0
      have hm₁0 : m₁ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hm₁0, sortedDist_zero_clampDistances_eq I hlb_mem hlbu] at hm₁
      linarith
    have hle1 : sortedDist I' k₀.succ ≤ d₁ := by
      rw [← hm₁]
      refine (sortedDist I').monotone (Fin.le_def.mpr ?_)
      change 1 ≤ m₁.val
      exact Nat.succ_le_of_lt hm₁_pos
    have hgt0 : lb < sortedDist I' k₀.succ := by
      rw [← sortedDist_zero_clampDistances_eq I hlb_mem hlbu]
      exact sortedDist_strictMono I' (Fin.castSucc_lt_succ (i := k₀))
    obtain ⟨i₁, j₁, hij₁'⟩ := (mem_distinctDistances_iff I' _).mp (sortedDist_mem I' k₀.succ)
    have hd_orig : sortedDist I' k₀.succ = I.dist i₁ j₁ := by
      rw [clampDistances_dist] at hij₁'
      split_ifs at hij₁' with h1 h2
      · linarith
      · linarith
      · exact hij₁'.symm
    have hmem_Sgt : sortedDist I' k₀.succ ∈ Sgt := by
      refine Finset.mem_filter.mpr ⟨?_, hgt0⟩
      rw [hd_orig]
      exact (mem_distinctDistances_iff I _).mpr ⟨i₁, j₁, rfl⟩
    exact le_antisymm hle1 (Finset.min'_le _ _ hmem_Sgt)
  have hcover_at_lb : ∃ y : κ → ℝ, IsFeasibleSetCoverLP I lb y := by
    obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I' hp
    obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2_of_facilitySet I' hS₀ hcard₀
    have hlt_inf : optValP2LP I' < lb + (d₁ - lb) := by rw [hlp_eq]; linarith
    rw [optValP2LP_def] at hlt_inf
    have hne_p2 : {r | ∃ sol, IsFeasibleP2LP I' sol ∧ objP2 I' sol = r}.Nonempty :=
      ⟨objP2 I' sol₀, ⟨sol₀, hfeas₀.1, rfl⟩⟩
    obtain ⟨_, ⟨sol, hlp, rfl⟩, hobj⟩ := exists_lt_of_csInf_lt hne_p2 hlt_inf
    rw [isFeasibleP2LP_iff] at hlp
    have hz₀_lt : sol.z k₀ < 1 := by
      have hterm_le : (sortedDist I' k₀.succ - sortedDist I' k₀.castSucc) * sol.z k₀ ≤
          ∑ k : Fin (numDistinctSteps I'),
            (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k := by
        refine Finset.single_le_sum
          (f := fun k : Fin (numDistinctSteps I') ↦
            (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k)
          (fun k _ ↦ ?_) (Finset.mem_univ k₀)
        have hpos := sortedDist_strictMono I' (Fin.castSucc_lt_succ (i := k))
        exact mul_nonneg (by linarith) (hlp.2.1 k).1
      have h0 : (0 : Fin (numDistinctSteps I' + 1)) = k₀.castSucc := rfl
      have hcast : sortedDist I' k₀.castSucc = lb :=
        sortedDist_zero_clampDistances_eq I hlb_mem hlbu
      rw [objP2_def, h0] at hobj
      rw [hcast] at hobj hterm_le
      rw [hk₀_succ] at hterm_le
      nlinarith
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [isFeasibleSetCoverLP_iff]
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩
    have hcon := hlp.2.2.2.2 i k₀
    rw [hk₀_succ] at hcon
    have hex : ∃ j ∈ Finset.univ.filter (fun j ↦ I'.dist i j < d₁), sol.y j ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero hall] at hcon
      linarith
    obtain ⟨j₀, hj₀, _⟩ := hex
    have hd'_lt : I'.dist i j₀ < d₁ := (Finset.mem_filter.mp hj₀).2
    have hd_le : I.dist i j₀ ≤ lb := by
      by_contra hnot
      push Not at hnot
      by_cases hjub : I.dist i j₀ ≤ ub
      · rw [clampDistances_dist_eq_of_le_ub hlbu hjub] at hd'_lt
        have hd_lt : I.dist i j₀ < d₁ := (le_max_right _ _).trans_lt hd'_lt
        have hmem_Sgt : I.dist i j₀ ∈ Sgt :=
          Finset.mem_filter.mpr ⟨(mem_distinctDistances_iff I _).mpr ⟨i, j₀, rfl⟩, hnot⟩
        exact not_le_of_gt hd_lt (Finset.min'_le _ _ hmem_Sgt)
      · push Not at hjub
        rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
          ite_eq_left_iff.mpr (by intro h; exact absurd hjub h)] at hd'_lt
        linarith
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ lb) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hd_le⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.one_le_card.mpr ⟨j₀, hj₀_mem⟩
  refine ⟨hcover_at_lb, ?_⟩
  have hbdd_sc : BddBelow {v | ∃ y : κ → ℝ, IsFeasibleSetCoverLP I lb y ∧ ∑ j : κ, y j = v} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [isFeasibleSetCoverLP_iff] at hy
    exact Finset.sum_nonneg fun j _ ↦ (hy.1 j).1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I' hp
  obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2_of_facilitySet I' hS₀ hcard₀
  let Nκ : ℝ := (Fintype.card κ : ℝ)
  have hNκ_pos : 0 < Nκ := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := min ((d₁ - lb) / 2) ((d₁ - lb) * ε / Nκ)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos (sub_pos.mpr hd₁_gt))
      (div_pos (mul_pos (sub_pos.mpr hd₁_gt) hε) hNκ_pos)
  have hlt_inf : optValP2LP I' < lb + δ := by rw [hlp_eq]; linarith
  rw [optValP2LP_def] at hlt_inf
  have hne_p2 : {r | ∃ sol, IsFeasibleP2LP I' sol ∧ objP2 I' sol = r}.Nonempty :=
    ⟨objP2 I' sol₀, ⟨sol₀, hfeas₀.1, rfl⟩⟩
  obtain ⟨_, ⟨sol, hlp, rfl⟩, hobj⟩ := exists_lt_of_csInf_lt hne_p2 hlt_inf
  rw [isFeasibleP2LP_iff] at hlp
  have hz₀_lt : sol.z k₀ < min (1 / 2) (ε / Nκ) := by
    have hterm_le : (sortedDist I' k₀.succ - sortedDist I' k₀.castSucc) * sol.z k₀ ≤
        ∑ k : Fin (numDistinctSteps I'),
          (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k := by
      refine Finset.single_le_sum
        (f := fun k : Fin (numDistinctSteps I') ↦
          (sortedDist I' k.succ - sortedDist I' k.castSucc) * sol.z k)
        (fun k _ ↦ ?_) (Finset.mem_univ k₀)
      have hpos := sortedDist_strictMono I' (Fin.castSucc_lt_succ (i := k))
      exact mul_nonneg (by linarith) (hlp.2.1 k).1
    have h0 : (0 : Fin (numDistinctSteps I' + 1)) = k₀.castSucc := rfl
    have hcast : sortedDist I' k₀.castSucc = lb :=
      sortedDist_zero_clampDistances_eq I hlb_mem hlbu
    rw [objP2_def, h0] at hobj
    rw [hcast] at hobj hterm_le
    rw [hk₀_succ] at hterm_le
    have hmul_lt : (d₁ - lb) * sol.z k₀ < δ := by linarith
    refine lt_min ?_ ?_
    · have h1 : (d₁ - lb) * sol.z k₀ < (d₁ - lb) / 2 :=
        hmul_lt.trans_le (min_le_left _ _)
      nlinarith
    · have h2 : (d₁ - lb) * sol.z k₀ < (d₁ - lb) * ε / Nκ :=
        hmul_lt.trans_le (min_le_right _ _)
      rw [mul_div_assoc] at h2
      exact lt_of_mul_lt_mul_left h2 (by linarith)
  let z₀ : ℝ := sol.z k₀
  have hz₀_nonneg : 0 ≤ z₀ := (hlp.2.1 k₀).1
  let y_tilde : κ → ℝ := fun j ↦ min 1 (sol.y j + z₀)
  have hy_tilde_feas : IsFeasibleSetCoverLP I lb y_tilde := by
    rw [isFeasibleSetCoverLP_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · constructor
      · exact le_min zero_le_one (add_nonneg (hlp.1 j).1 hz₀_nonneg)
      · exact min_le_left _ _
    · have hcon := hlp.2.2.2.2 i k₀
      rw [hk₀_succ] at hcon
      have hsub : Finset.univ.filter (fun j ↦ I'.dist i j < d₁) ⊆
          Finset.univ.filter (fun j ↦ I.dist i j ≤ lb) := by
        intro j hj
        have hd'_lt : I'.dist i j < d₁ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hnot
        push Not at hnot
        by_cases hjub : I.dist i j ≤ ub
        · rw [clampDistances_dist_eq_of_le_ub hlbu hjub] at hd'_lt
          have hd_lt : I.dist i j < d₁ := (le_max_right _ _).trans_lt hd'_lt
          have hmem_Sgt : I.dist i j ∈ Sgt :=
            Finset.mem_filter.mpr ⟨(mem_distinctDistances_iff I _).mpr ⟨i, j, rfl⟩, hnot⟩
          exact not_le_of_gt hd_lt (Finset.min'_le _ _ hmem_Sgt)
        · push Not at hjub
          rw [clampDistances_dist, ite_eq_right_iff.mpr (by intro h; linarith),
            ite_eq_left_iff.mpr (by intro h; exact absurd hjub h)] at hd'_lt
          linarith
      have hsum_ge : 1 - z₀ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ lb), sol.y j := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hlp.1 j).1
        dsimp [z₀]
        linarith
      let Bi := Finset.univ.filter (fun j ↦ I.dist i j ≤ lb)
      by_cases hsat : ∃ j ∈ Bi, 1 ≤ sol.y j + z₀
      · obtain ⟨j₁, hj₁Bi, hj₁_ge⟩ := hsat
        have hy₁ : y_tilde j₁ = 1 := min_eq_left hj₁_ge
        rw [← hy₁]
        refine Finset.single_le_sum (fun j _ ↦ ?_) hj₁Bi
        exact le_min zero_le_one (add_nonneg (hlp.1 j).1 hz₀_nonneg)
      · push Not at hsat
        have hfilt_ne : Bi.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hemp' : Finset.univ.filter (fun j ↦ I.dist i j ≤ lb) = ∅ := hemp
          rw [hemp', Finset.sum_empty] at hsum_ge
          have : z₀ < 1 / 2 := hz₀_lt.trans_le (min_le_left _ _)
          linarith
        obtain ⟨j₁, hj₁⟩ := hfilt_ne
        have hsum_tilde :
            ∑ j ∈ Bi, y_tilde j = (∑ j ∈ Bi, sol.y j) + (Bi.card : ℝ) * z₀ := by
          have hcongr : ∑ j ∈ Bi, y_tilde j = ∑ j ∈ Bi, (sol.y j + z₀) :=
            Finset.sum_congr rfl fun j hj ↦ min_eq_right (hsat j hj).le
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        change 1 ≤ ∑ j ∈ Bi, y_tilde j
        rw [hsum_tilde]
        have hcard_ge : (1 : ℝ) ≤ (Bi.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨j₁, hj₁⟩
        have hz_term : z₀ ≤ (Bi.card : ℝ) * z₀ := by nlinarith
        linarith
  have hsum_tilde_le : ∑ j : κ, y_tilde j ≤ (I.p : ℝ) + ε := by
    have hle_add : ∑ j : κ, y_tilde j ≤ ∑ j : κ, (sol.y j + z₀) :=
      Finset.sum_le_sum fun j _ ↦ min_le_right _ _
    have htot : ∑ j : κ, (sol.y j + z₀) = ∑ j : κ, sol.y j + Nκ * z₀ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nκ]
    have h2 : Nκ * z₀ ≤ ε := by
      have hz_eps : z₀ ≤ ε / Nκ := (hz₀_lt.trans_le (min_le_right _ _)).le
      calc
        Nκ * z₀ ≤ Nκ * (ε / Nκ) := mul_le_mul_of_nonneg_left hz_eps hNκ_pos.le
        _ = ε := mul_div_cancel₀ _ hNκ_pos.ne'
    have hsum_y : ∑ j : κ, sol.y j ≤ (I.p : ℝ) := by
      simpa [I'] using hlp.2.2.2.1
    linarith
  rw [optValSetCoverLP_def]
  exact (csInf_le hbdd_sc ⟨y_tilde, hy_tilde_feas, rfl⟩).trans hsum_tilde_le

/-- The Step 1 fixed point over $(P_2)$ coincides with Elloumi–Labbé–Pochet's $LB^*$. -/
theorem step1FixedPoint_eq_elloumiLBStar (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {ub : ℝ} (hub : optRadius I ≤ ub) :
    step1Bound I ub (lb0 I) (numDistinctSteps I + 1) = elloumiLBStar I := by
  classical
  let lbStar := step1Bound I ub (lb0 I) (numDistinctSteps I + 1)
  have hlbStar_mem : lbStar ∈ distinctDistances I :=
    step1Bound_mem_distinctDistances I hp (lb0_mem_distinctDistances I)
      (lb0_le_optRadius I hp) hub _
  have hlbStar_le_opt : lbStar ≤ optRadius I :=
    step1Bound_le_optRadius I hp (lb0_le_optRadius I hp) hub _
  have hfixed : step1Iter I ub lbStar = lbStar :=
    step1Bound_terminates I hp (lb0_mem_distinctDistances I) (lb0_le_optRadius I hp) hub
  have hsc_lbStar : IsSetCoverLPFeasibleWithinBudget I lbStar :=
    isSetCoverLPFeasibleWithinBudget_of_step1FixedPoint I hp hlbStar_mem hlbStar_le_opt hub hfixed
  let S := (distinctDistances I).filter (fun d ↦ IsSetCoverLPFeasibleWithinBudget I d)
  have hlbStar_in_S : lbStar ∈ S := Finset.mem_filter.mpr ⟨hlbStar_mem, hsc_lbStar⟩
  have hS_ne : S.Nonempty := ⟨lbStar, hlbStar_in_S⟩
  have helloumi_eq : elloumiLBStar I = S.min' hS_ne := by
    dsimp only [elloumiLBStar]
    split_ifs with hS
    · rfl
    · exact absurd hS_ne hS
  rw [helloumi_eq]
  apply le_antisymm
  · obtain ⟨y_min, hy_min⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2.1
    have hmin_mem : S.min' hS_ne ∈ distinctDistances I :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1
    have hmin_sc : IsSetCoverLPFeasibleWithinBudget I (S.min' hS_ne) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hmin_le_opt : S.min' hS_ne ≤ optRadius I := by
      obtain ⟨m, hm⟩ := optRadius_mem_range_sortedDist I hp
      refine Finset.min'_le S (optRadius I) (Finset.mem_filter.mpr ⟨?_, ?_⟩)
      · rw [← hm]; exact sortedDist_mem I m
      · exact isSetCoverLPFeasibleWithinBudget_optRadius I hp
    have hstep_le : ∀ n, step1Bound I ub (lb0 I) n ≤ S.min' hS_ne := by
      intro n
      induction n with
      | zero => exact lb0_le_of_isFeasibleSetCoverLP I hy_min
      | succ n ih =>
        rw [step1Bound_succ, step1Iter_def]
        refine roundUpToDist_le_of_mem_of_le I hmin_mem ?_
        exact optValP2LP_clampDistances_le_of_setCover I hp hmin_mem ih
          (hmin_le_opt.trans hub) hmin_sc
    exact hstep_le (numDistinctSteps I + 1)
  · exact Finset.min'_le S lbStar hlbStar_in_S

end

end Papers.arxiv_2302_04591
