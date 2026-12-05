module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghua Li, Maximilien Gadouleau, Jiaojiao
   Wang, Dabin Zheng, "A New Centralized Multi-Node Repair Scheme of MSR codes with
   Error-Correcting Capability", arXiv:2309.15668 (v1), https://arxiv.org/abs/2309.15668.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15668.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# UER Multi-Node Cut-Set Lower Bound and Equality Characterization

This module formalizes Lemma 1 (`\label{WDLT}`) and Theorem 1 (`\label{bound2}`, Eq. (4)
`\label{cut-bound2}`, Eq. (7) `\label{betai}`) of Shenghua Li, Maximilien Gadouleau, Jiaojiao
Wang, and Dabin Zheng, *"A New Centralized Multi-Node Repair Scheme of MSR codes with
Error-Correcting Capability"* (`arXiv:2309.15668v1`):

* **Lemma 1** (`lemma_WDLT`, `\label{WDLT}`): unconditional proof from `TauCeti.IsMDSArrayCode C k`
  that for any UER multi-node repair scheme of $1 \le h \le k$ failed nodes from $d \ge k + 2e$
  helper nodes tolerating $e$ erroneous helper nodes, the number of symbols downloaded from any
  $(d - 2e - k + h)$-subset of helper nodes is at least $h l$.
* **Theorem 1** (`theorem_bound2`, `theorem_bound2_rat`, `uerPairRepairBandwidth_cutSet_bound`,
  `uerRepairBandwidth_cutSet_bound`, `uerRepairBandwidth_cutSet_bound_rat`,
  `HasUEROptimalRepairProperty.uerRepairBandwidth_eq`, `theorem_bound2_eq_iff`, `\label{bound2}`,
  Eq. (4) `\label{cut-bound2}`, Eq. (7) `\label{betai}`): the UER multi-node repair bandwidth
  cut-set bound
  $$\beta(h, d, e) \ge \frac{d h l}{d - 2e - k + h}$$
  and the necessary and sufficient uniform-download condition
  $\beta_i = \frac{h l}{d - 2e - k + h}$ for all $i \in \mathcal{R}$ when $h < k + 2e$.
* **Boundary counterexamples and non-vacuity**
  (`counterexample_theorem_bound2_boundary_h_eq_k_add_two_e`,
  `counterexample_theorem_bound2_boundary_h_gt_k`, `exists_mdsArrayCode_fin6_one`,
  `exists_mdsArrayCode_fin6_two`): explicit counterexamples showing that uniform per-node downloads
  fail when $h = k + 2e$ (as in Example 2's parameters $(6, 2, 2, 4, 0)$) and that the lower bound
  (4) fails when $h > k$, together with concrete finite-field MDS array code witnesses.
-/

public section

namespace Papers.arxiv_2309_15668

open TauCeti

/-! ### Lemma 1 (`\label{WDLT}`) and Theorem 1 (`\label{bound2}`, `\label{betai}`) -/

/-- **Lemma 1** (`\label{WDLT}`, cited from Wang–Zheng–Li–Tang 2023): Let $\mathcal{C}$ be an
$(n, k, l)$ MDS array code over a finite field $\mathbb{F}$. Suppose that $h \le k$ failed nodes
$\mathcal{E}$ are repaired by $d \ge k + 2e$ helper nodes $\mathcal{R}$, with up to $e$ of them
providing erroneous information. Then the total number of symbols over $\mathbb{F}$ downloaded
from any $(d - 2e - k + h)$-subset $T \subseteq \mathcal{R}$ of helper nodes is at least $h l$. -/
theorem lemma_WDLT {F ν α : Type*} [Field F] [Finite F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k)
    {E R : Set ν} (hE : E.ncard = h) (hR : R.ncard = d)
    (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    {β : R → ℕ} (hrep : HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β)
    {T : Set ν} [Fintype T] (hTR : T ⊆ R) (hT : T.ncard = d - 2 * e - k + h) :
    h * Fintype.card α ≤ ∑ i : T, β ⟨i.1, hTR i.2⟩ := by
  classical
  obtain ⟨hdisj, download, recover, hrec⟩ := hrep
  let I : Set ν := R \ T
  have hI_card : I.ncard = k - h + 2 * e := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hTR (Set.toFinite R)
    change I.ncard + T.ncard = R.ncard at hsum
    omega
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ :=
    Set.exists_subset_card_eq (s := I) (n := k - h) (by omega)
  let I_err : Set ν := I \ I₀
  have hI_err_card : I_err.ncard = 2 * e := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hI₀_sub (Set.toFinite I)
    change I_err.ncard + I₀.ncard = I.ncard at hsum
    omega
  obtain ⟨I₁, hI₁_sub, hI₁_card⟩ :=
    Set.exists_subset_card_eq (s := I_err) (n := e) (by omega)
  let I₂ : Set ν := I_err \ I₁
  have hI₂_card : I₂.ncard = e := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hI₁_sub (Set.toFinite I_err)
    change I₂.ncard + I₁.ncard = I_err.ncard at hsum
    omega
  have hI₀_R : I₀ ⊆ R := hI₀_sub.trans Set.sdiff_subset
  have hdisj_EI₀ : Disjoint E I₀ := hdisj.mono_right hI₀_R
  let S' : Set ν := E ∪ I₀
  have hS'_card : S'.ncard = k := by
    rw [Set.ncard_union_eq hdisj_EI₀, hE, hI₀_card]
    omega
  let cOf : (E → (α → F)) → C := fun v ↦
    (hmds.equiv hS'_card).symm fun x : S' ↦
      if hx : x.1 ∈ E then v ⟨x.1, hx⟩ else 0
  have hcOf_E : ∀ (v : E → (α → F)) (i : E), (cOf v).1 i.1 = v i := by
    intro v i
    have hmem : i.1 ∈ S' := Or.inl i.2
    have hev := hmds.equiv_symm_apply hS'_card
      (fun x : S' ↦ if hx : x.1 ∈ E then v ⟨x.1, hx⟩ else 0) ⟨i.1, hmem⟩
    simpa [cOf, i.2] using hev
  have hcOf_I₀ : ∀ (v : E → (α → F)) {x : ν}, x ∈ I₀ → (cOf v).1 x = 0 := by
    intro v x hx
    have hmem : x ∈ S' := Or.inr hx
    have hnotE : x ∉ E := Set.disjoint_right.mp hdisj_EI₀ hx
    have hev := hmds.equiv_symm_apply hS'_card
      (fun y : S' ↦ if hy : y.1 ∈ E then v ⟨y.1, hy⟩ else 0) ⟨x, hmem⟩
    simpa [cOf, hnotE] using hev
  let φ : (E → (α → F)) → (∀ i : T, Fin (β ⟨i.1, hTR i.2⟩) → F) :=
    fun v i ↦ download ⟨i.1, hTR i.2⟩ ((cOf v).1 i.1)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hv
    let d₁ : ∀ i : R, Fin (β i) → F := fun i ↦ download i ((cOf v₁).1 i.1)
    let d₂ : ∀ i : R, Fin (β i) → F := fun i ↦ download i ((cOf v₂).1 i.1)
    let err₁ : ∀ i : R, Fin (β i) → F :=
      fun i ↦ if i.1 ∈ I₁ then d₂ i - d₁ i else 0
    let err₂ : ∀ i : R, Fin (β i) → F :=
      fun i ↦ if i.1 ∈ I₂ then d₁ i - d₂ i else 0
    have herr₁_sub : {i : R | err₁ i ≠ 0} ⊆ Subtype.val ⁻¹' I₁ := by
      intro i hi
      simp only [Set.mem_ofPred_eq, err₁] at hi
      by_cases h1 : i.1 ∈ I₁
      · exact h1
      · simp [h1] at hi
    have herr₁_le : {i : R | err₁ i ≠ 0}.ncard ≤ e := by
      have himg : (Subtype.val '' {i : R | err₁ i ≠ 0}) ⊆ I₁ := by
        rintro _ ⟨i, hi, rfl⟩
        exact herr₁_sub hi
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard himg (Set.toFinite I₁)).trans hI₁_card.le
    have herr₂_sub : {i : R | err₂ i ≠ 0} ⊆ Subtype.val ⁻¹' I₂ := by
      intro i hi
      simp only [Set.mem_ofPred_eq, err₂] at hi
      by_cases h2 : i.1 ∈ I₂
      · exact h2
      · simp [h2] at hi
    have herr₂_le : {i : R | err₂ i ≠ 0}.ncard ≤ e := by
      have himg : (Subtype.val '' {i : R | err₂ i ≠ 0}) ⊆ I₂ := by
        rintro _ ⟨i, hi, rfl⟩
        exact herr₂_sub hi
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard himg (Set.toFinite I₂)).trans hI₂_card.le
    have hsum_eq : (fun i : R ↦ d₁ i + err₁ i) = (fun i : R ↦ d₂ i + err₂ i) := by
      ext i k
      by_cases hi1 : i.1 ∈ I₁
      · have hi2 : i.1 ∉ I₂ := fun h2 ↦ h2.2 hi1
        simp [err₁, err₂, hi1, hi2]
      · by_cases hi2 : i.1 ∈ I₂
        · simp [err₁, err₂, hi1, hi2]
        · have hnot_err : i.1 ∉ I_err := fun herr ↦ hi2 ⟨herr, hi1⟩
          by_cases hiT : i.1 ∈ T
          · have hTeq := congrFun (congrFun hv ⟨i.1, hiT⟩) k
            simp only [φ] at hTeq
            simp [err₁, err₂, hi1, hi2, d₁, d₂, hTeq]
          · have hiI : i.1 ∈ I := ⟨i.2, hiT⟩
            have hiI₀ : i.1 ∈ I₀ := by
              by_contra hnot0
              exact hnot_err ⟨hiI, hnot0⟩
            have hc1 := hcOf_I₀ v₁ hiI₀
            have hc2 := hcOf_I₀ v₂ hiI₀
            simp [err₁, err₂, hi1, hi2, d₁, d₂, hc1, hc2]
    have hrec1 := hrec (cOf v₁).1 (cOf v₁).2 err₁ herr₁_le
    have hrec2 := hrec (cOf v₂).1 (cOf v₂).2 err₂ herr₂_le
    change recover (fun i ↦ d₁ i + err₁ i) = fun i : E ↦ (cOf v₁).1 i.1 at hrec1
    change recover (fun i ↦ d₂ i + err₂ i) = fun i : E ↦ (cOf v₂).1 i.1 at hrec2
    rw [hsum_eq, hrec2] at hrec1
    ext i a
    have hi_eq := congrFun (congrFun hrec1 i) a
    simpa [hcOf_E] using hi_eq.symm
  have hcard := Nat.card_le_card_of_injective φ hφ_inj
  have hcardE : Nat.card E = h := by
    rwa [Set.ncard_def] at hE
  rw [Nat.card_fun, Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card (α := α),
    hcardE, ← pow_mul, mul_comm (Fintype.card α) h] at hcard
  simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hcard
  exact (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp hcard

/-- Binomial double-counting inequality (lines 320–327 in the proof of Theorem 1): if every
$m$-subset $T \subseteq \mathcal{R}$ ($|\mathcal{R}| = d$, $1 \le m \le d$) has
$\sum_{i \in T} \beta_i \ge h l$, then
$$d \cdot (h l) \le m \cdot \sum_{i \in \mathcal{R}} \beta_i,$$
and when $1 \le m < d$, equality holds if and only if $m \cdot \beta_i = h l$ for all
$i \in \mathcal{R}$. -/
theorem subset_sum_cutSet_bound_and_eq_iff {ι : Type*}
    {D : Finset ι} {d m L : ℕ} (hD : D.card = d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (β : ι → ℕ) (hsub : ∀ T ∈ D.powersetCard m, L ≤ ∑ i ∈ T, β i) :
    d * L ≤ m * ∑ i ∈ D, β i ∧
      ((∀ i ∈ D, m * β i = L) → m * ∑ i ∈ D, β i = d * L) ∧
      (m < d → m * ∑ i ∈ D, β i = d * L → ∀ i ∈ D, m * β i = L) := by
  classical
  have hsum_all : (D.powersetCard m).card * L ≤ ∑ T ∈ D.powersetCard m, ∑ i ∈ T, β i := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun T hT ↦ hsub T hT
  have hswap :
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, β i =
        ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * β i := by
    calc
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, β i
          = ∑ T ∈ D.powersetCard m, ∑ i ∈ D, (if i ∈ T then β i else 0) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hTsub : T ⊆ D := (Finset.mem_powersetCard.mp hT).1
            exact (Finset.sum_congr rfl fun i hiT ↦ by simp [hiT]).trans
              (Finset.sum_subset hTsub fun i _ hiT ↦ by simp [hiT])
      _ = ∑ i ∈ D, ∑ T ∈ D.powersetCard m, (if i ∈ T then β i else 0) := Finset.sum_comm
      _ = ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * β i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcount :
      ∀ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card = (d - 1).choose (m - 1) := by
    intro i hiD
    have hbij :
        ((D.powersetCard m).filter fun T ↦ i ∈ T).card =
          ((D.erase i).powersetCard (m - 1)).card := by
      refine Finset.card_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTm, hiT⟩
        rcases Finset.mem_powersetCard.mp hTm with ⟨hTD, hTcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase i hTD, ?_⟩
        rw [Finset.card_erase_of_mem hiT, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        have hiU : i ∉ U := fun hi ↦ Finset.notMem_erase i D (hUsub hi)
        refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hiD, hUsub.trans (Finset.erase_subset i D)⟩,
            by rw [Finset.card_insert_of_notMem hiU, hUcard]; omega⟩,
          Finset.mem_insert_self i U⟩, Finset.erase_insert hiU⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hiD, hD]
  have hrhs :
      (∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * β i) =
        (d - 1).choose (m - 1) * ∑ i ∈ D, β i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcount i hi]
  have hchoose_mul : m * d.choose m = d * (d - 1).choose (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq d' m').symm
  have hc_pos : 0 < (d - 1).choose (m - 1) := Nat.choose_pos (by omega)
  have hbound : d * L ≤ m * ∑ i ∈ D, β i := by
    rw [hswap, hrhs, Finset.card_powersetCard, hD] at hsum_all
    have hmul : m * (d.choose m * L) ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, β i) :=
      Nat.mul_le_mul_left m hsum_all
    have hmul2 :
        (d - 1).choose (m - 1) * (d * L) ≤ (d - 1).choose (m - 1) * (m * ∑ i ∈ D, β i) := by
      calc
        (d - 1).choose (m - 1) * (d * L) = (d * (d - 1).choose (m - 1)) * L := by ring
        _ = (m * d.choose m) * L := by rw [hchoose_mul]
        _ = m * (d.choose m * L) := by ring
        _ ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, β i) := hmul
        _ = (d - 1).choose (m - 1) * (m * ∑ i ∈ D, β i) := by ring
    exact Nat.le_of_mul_le_mul_left hmul2 hc_pos
  refine ⟨hbound, ?_, ?_⟩
  · intro hunif
    calc
      m * ∑ i ∈ D, β i = ∑ i ∈ D, m * β i := Finset.mul_sum _ _ _
      _ = ∑ _i ∈ D, L := Finset.sum_congr rfl fun i hi ↦ hunif i hi
      _ = d * L := by rw [Finset.sum_const, hD, smul_eq_mul]
  · intro hlt heq i hiD
    have hsum_eq : ∑ T ∈ D.powersetCard m, L = ∑ T ∈ D.powersetCard m, ∑ x ∈ T, β x := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hD, hswap, hrhs]
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      calc
        m * (d.choose m * L) = (m * d.choose m) * L := by ring
        _ = (d * (d - 1).choose (m - 1)) * L := by rw [hchoose_mul]
        _ = (d - 1).choose (m - 1) * (d * L) := by ring
        _ = (d - 1).choose (m - 1) * (m * ∑ x ∈ D, β x) := by rw [← heq]
        _ = m * ((d - 1).choose (m - 1) * ∑ x ∈ D, β x) := by ring
    have hall_T : ∀ T ∈ D.powersetCard m, ∑ x ∈ T, β x = L := by
      intro T hT
      exact ((Finset.sum_eq_sum_iff_of_le hsub).mp hsum_eq T hT).symm
    have hβ_const : ∀ j ∈ D, β j = β i := by
      intro j hjD
      by_cases hij : j = i
      · subst hij; rfl
      · have hrem_card : m - 1 ≤ ((D.erase i).erase j).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, hjD⟩),
            Finset.card_erase_of_mem hiD, hD]
          omega
        obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hrem_card
        have hiU : i ∉ U :=
          fun hmem ↦ Finset.notMem_erase i D ((Finset.erase_subset j _) (hU_sub hmem))
        have hjU : j ∉ U := fun hmem ↦ Finset.notMem_erase j (D.erase i) (hU_sub hmem)
        have hUD : U ⊆ D :=
          hU_sub.trans ((Finset.erase_subset j _).trans (Finset.erase_subset i D))
        have hTi : insert i U ∈ D.powersetCard m := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hiD, hUD⟩, ?_⟩
          rw [Finset.card_insert_of_notMem hiU, hU_card]
          omega
        have hTj : insert j U ∈ D.powersetCard m := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hjD, hUD⟩, ?_⟩
          rw [Finset.card_insert_of_notMem hjU, hU_card]
          omega
        have hsum_i := hall_T (insert i U) hTi
        have hsum_j := hall_T (insert j U) hTj
        rw [Finset.sum_insert hiU] at hsum_i
        rw [Finset.sum_insert hjU] at hsum_j
        omega
    have hsum_const : ∑ j ∈ D, β j = d * β i := by
      calc
        ∑ j ∈ D, β j = ∑ _j ∈ D, β i := Finset.sum_congr rfl fun j hj ↦ hβ_const j hj
        _ = d * β i := by rw [Finset.sum_const, hD, smul_eq_mul]
    rw [hsum_const] at heq
    have hd_pos : 0 < d := by omega
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc
      d * (m * β i) = m * (d * β i) := by ring
      _ = d * L := heq

/-- **Theorem 1 (UER Multi-Node Cut-Set Bound)** (`\label{bound2}`, Eq. (4) `\label{cut-bound2}`):
For any $(n, k, l)$ MDS array code $\mathcal{C}$ over a finite field $\mathbb{F}$, any
$1 \le h \le k$ failed nodes $\mathcal{E}$, and any $d \ge k + 2e$ helper nodes $\mathcal{R}$
with up to $e$ erroneous helper nodes, any UER multi-node repair scheme downloading $\beta_i$
symbols from $i \in \mathcal{R}$ satisfies
$$d \cdot h \cdot l \le (d - 2e - k + h) \cdot \sum_{i \in \mathcal{R}} \beta_i.$$ -/
theorem theorem_bound2 {F ν α : Type*} [Field F] [Finite F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    {E R : Set ν} [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d)
    {β : R → ℕ} (hrep : HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β) :
    d * (h * Fintype.card α) ≤ (d - 2 * e - k + h) * ∑ i : R, β i := by
  classical
  let β_ext : ν → ℕ := fun i ↦ if hi : i ∈ R then β ⟨i, hi⟩ else 0
  have hsum_eq : ∑ i : R, β i = ∑ i ∈ R.toFinset, β_ext i := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Set.mem_toFinset.mpr i.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ by simp [β_ext, i.2]
  rw [hsum_eq]
  have hR_card : R.toFinset.card = d := by rwa [Set.ncard_eq_toFinset_card'] at hR
  refine (subset_sum_cutSet_bound_and_eq_iff hR_card (by omega) (by omega) β_ext ?_).1
  intro T hT
  rcases Finset.mem_powersetCard.mp hT with ⟨hTR_fin, hT_card⟩
  have hTR : (T : Set ν) ⊆ R := fun x hx ↦ Set.mem_toFinset.mp (hTR_fin hx)
  have hT_ncard : (T : Set ν).ncard = d - 2 * e - k + h := by
    rwa [Set.ncard_coe_finset]
  have hlem := lemma_WDLT hmds hE hR hhk hkd hrep hTR hT_ncard
  have hsub_sum : ∑ i : (T : Set ν), β ⟨i.1, hTR i.2⟩ = ∑ i ∈ T, β_ext i := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ by simp [β_ext, hTR i.2]
  exact hlem.trans_eq hsub_sum

/-- Rational division form of **Theorem 1** (`\label{bound2}`, Eq. (4) `\label{cut-bound2}`):
$$\frac{d h l}{d - 2e - k + h} \le \sum_{i \in \mathcal{R}} \beta_i.$$ -/
theorem theorem_bound2_rat {F ν α : Type*} [Field F] [Finite F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    {E R : Set ν} [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d)
    {β : R → ℕ} (hrep : HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β) :
    ((d : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) / ((d - 2 * e - k + h : ℕ) : ℚ) ≤
      ∑ i : R, (β i : ℚ) := by
  have hnat := theorem_bound2 hmds hh hhk hkd hE hR hrep
  have hpos : (0 : ℚ) < ((d - 2 * e - k + h : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < d - 2 * e - k + h)
  rw [div_le_iff₀ hpos]
  have hcast : ((d : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) ≤
      ((d - 2 * e - k + h : ℕ) : ℚ) * ∑ i : R, (β i : ℚ) := by
    exact_mod_cast (by simpa [mul_assoc] using hnat)
  linarith

/-- Every `(n, k, l)` MDS array code admits a trivial UER multi-node repair scheme for any
disjoint failed set `E` and `d`-subset `R` with `k + 2 * e ≤ d` by downloading all `l` symbols
from each helper node `i ∈ R` (total bandwidth `d * l`). -/
theorem exists_hasUERMultiNodeRepair_trivial {F ν α : Type*} [Field F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hkd : k + 2 * e ≤ d)
    {E R : Set ν} (hR : R.ncard = d) (hdisj : Disjoint E R) :
    HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e (fun _ ↦ Fintype.card α) := by
  classical
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let download : ∀ _ : R, (α → F) → (Fin (Fintype.card α) → F) := fun _ v m ↦ v (eα.symm m)
  let decode : (∀ _ : R, Fin (Fintype.card α) → F) → (E → (α → F)) := fun recVec ↦
    if h : ∃ c ∈ C, {i : R | recVec i ≠ fun m ↦ c i.1 (eα.symm m)}.ncard ≤ e then
      fun i : E ↦ h.choose i.1
    else
      0
  refine ⟨hdisj, download, decode, fun c hc err herr ↦ ?_⟩
  let recVec : ∀ _ : R, Fin (Fintype.card α) → F := fun i ↦ download i (c i.1) + err i
  have herr_eq : {i : R | recVec i ≠ fun m ↦ c i.1 (eα.symm m)} = {i : R | err i ≠ 0} := by
    ext i
    simp [recVec, download]
  have hex : ∃ c' ∈ C, {i : R | recVec i ≠ fun m ↦ c' i.1 (eα.symm m)}.ncard ≤ e :=
    ⟨c, hc, herr_eq.symm ▸ herr⟩
  dsimp only [decode]
  change (if h : ∃ c' ∈ C, {i : R | recVec i ≠ fun m ↦ c' i.1 (eα.symm m)}.ncard ≤ e then
      fun i : E ↦ h.choose i.1 else 0) = fun i : E ↦ c i.1
  simp only [hex, ↓reduceDIte]
  let c' := hex.choose
  have hc' : c' ∈ C := hex.choose_spec.1
  let B₁ : Set R := {i : R | recVec i ≠ fun m ↦ c' i.1 (eα.symm m)}
  let B₂ : Set R := {i : R | recVec i ≠ fun m ↦ c i.1 (eα.symm m)}
  have hB_le : (B₁ ∪ B₂).ncard ≤ 2 * e := by
    have hunion := Set.ncard_union_le B₁ B₂
    have h1 : B₁.ncard ≤ e := hex.choose_spec.2
    have h2 : B₂.ncard ≤ e := by rwa [show B₂ = {i : R | err i ≠ 0} from herr_eq]
    omega
  have hcardR : (Set.univ : Set R).ncard = d := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, hR]
  have hGood_ge : k ≤ (Set.univ \ (B₁ ∪ B₂) : Set R).ncard := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), hcardR]
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Set.exists_subset_card_eq hGood_ge
  let S₁ : Set ν := Subtype.val '' S₀
  have hS₁_card : S₁.ncard = k := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, hS₀_card]
  have hc'_eq : (⟨c', hc'⟩ : C) = ⟨c, hc⟩ := by
    refine (hmds.bijective_restrict hS₁_card).1 ?_
    ext ⟨x, hx⟩ a
    rcases hx with ⟨r, hrS₀, rfl⟩
    have hrNotBad : r ∉ B₁ ∪ B₂ := by simpa using hS₀_sub hrS₀
    have h1 : recVec r = fun m ↦ c' r.1 (eα.symm m) := by
      by_contra hne; exact hrNotBad (Or.inl hne)
    have h2 : recVec r = fun m ↦ c r.1 (eα.symm m) := by
      by_contra hne; exact hrNotBad (Or.inr hne)
    have hm := congrFun (h1.symm.trans h2) (eα a)
    simpa using hm
  ext i a
  exact congrFun (congrFun (congrArg Subtype.val hc'_eq) i.1) a

/-- Cut-set lower bound for the pair minimax UER repair bandwidth
$\beta(\mathcal{E}, \mathcal{R}, e)$ (Section I.A, line 166). -/
theorem uerPairRepairBandwidth_cutSet_bound {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    {E R : Set ν} [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d) (hdisj : Disjoint E R) :
    d * (h * Fintype.card α) ≤
      (d - 2 * e - k + h) * uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e := by
  have hrep₀ := exists_hasUERMultiNodeRepair_trivial hmds hkd hR hdisj
  have hne : {B : ℕ | ∃ β : R → ℕ,
      HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β ∧ repairBandwidth β = B}.Nonempty :=
    ⟨repairBandwidth (fun _ : R ↦ Fintype.card α), _, hrep₀, rfl⟩
  obtain ⟨β, hrep, hbw⟩ := Nat.sInf_mem hne
  rw [uerPairRepairBandwidth_def, ← hbw, repairBandwidth_eq_sum]
  exact theorem_bound2 hmds hh hhk hkd hE hR hrep

/-- **Theorem 1 (Minimax Bandwidth Cut-Set Bound)** (`\label{bound2}`, Eq. (3) `\label{defhde}`,
Eq. (4) `\label{cut-bound2}`): for any $(n, k, l)$ MDS array code $\mathcal{C}$ over a finite
field $\mathbb{F}$, $1 \le h \le k$, and $k + 2e \le d \le n - h$, the UER $(h, d)$-repair
bandwidth $\beta(h, d, e)$ satisfies
$$d \cdot h \cdot l \le (d - 2e - k + h) \cdot \beta(h, d, e).$$ -/
theorem uerRepairBandwidth_cutSet_bound {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    (hdh : d + h ≤ Fintype.card ν) :
    d * (h * Fintype.card α) ≤
      (d - 2 * e - k + h) * uerRepairBandwidth (C : Set (ν → (α → F))) h d e := by
  classical
  let S : Set ℕ := {B : ℕ | ∃ (E R : Set ν) (_ : Fintype R),
    E.ncard = h ∧ R.ncard = d ∧ Disjoint E R ∧
      uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e = B}
  have hS_bdd : BddAbove S := by
    refine ⟨d * Fintype.card α, ?_⟩
    rintro B ⟨E, R, instR, -, hR, hdisj, rfl⟩
    have hrep₀ := exists_hasUERMultiNodeRepair_trivial hmds hkd hR hdisj
    have hcardR : Fintype.card R = d := by rwa [Set.fintypeCard_eq_ncard]
    have hle : uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e ≤
        repairBandwidth (fun _ : R ↦ Fintype.card α) :=
      Nat.sInf_le ⟨fun _ : R ↦ Fintype.card α, hrep₀, rfl⟩
    simpa [repairBandwidth_eq_sum, hcardR] using hle
  have hE_le : h ≤ (Set.univ : Set ν).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  obtain ⟨E, -, hE⟩ := Set.exists_subset_card_eq hE_le
  have hR_le : d ≤ (Set.univ \ E : Set ν).ncard := by
    rw [Set.ncard_sdiff (Set.subset_univ E) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, hE]
    omega
  obtain ⟨R, hR_sub, hR⟩ := Set.exists_subset_card_eq hR_le
  have hdisj : Disjoint E R := by
    rw [Set.disjoint_iff]
    intro x ⟨hxE, hxR⟩
    exact (hR_sub hxR).2 hxE
  have hpair := uerPairRepairBandwidth_cutSet_bound hmds hh hhk hkd hE hR hdisj
  have hmem : uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e ∈ S :=
    ⟨E, R, inferInstance, hE, hR, hdisj, rfl⟩
  have hle_sup : uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e ≤
      uerRepairBandwidth (C : Set (ν → (α → F))) h d e := by
    rw [uerRepairBandwidth_def]
    exact le_csSup hS_bdd hmem
  exact hpair.trans (Nat.mul_le_mul_left _ hle_sup)

/-- Rational division form of **Theorem 1** for $\beta(h, d, e)$ (`\label{bound2}`, Eq. (4)):
$$\frac{d h l}{d - 2e - k + h} \le \beta(h, d, e).$$ -/
theorem uerRepairBandwidth_cutSet_bound_rat {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hkd : k + 2 * e ≤ d)
    (hdh : d + h ≤ Fintype.card ν) :
    ((d : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) / ((d - 2 * e - k + h : ℕ) : ℚ) ≤
      (uerRepairBandwidth (C : Set (ν → (α → F))) h d e : ℚ) := by
  have hnat := uerRepairBandwidth_cutSet_bound hmds hh hhk hkd hdh
  have hpos : (0 : ℚ) < ((d - 2 * e - k + h : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < d - 2 * e - k + h)
  rw [div_le_iff₀ hpos]
  have hcast : ((d : ℚ) * (h : ℚ) * (Fintype.card α : ℚ)) ≤
      ((d - 2 * e - k + h : ℕ) : ℚ) *
        (uerRepairBandwidth (C : Set (ν → (α → F))) h d e : ℚ) := by
    exact_mod_cast (by simpa [mul_assoc] using hnat)
  linarith

/-- Whenever $1 \le h \le k$ over a finite field, the UER $(h, d)$-optimal repair property
implies that the minimax UER repair bandwidth $\beta(h, d, e)$ achieves equality in the cut-set
bound (4): $(d - 2e - k + h) \beta(h, d, e) = d h l$. -/
theorem HasUEROptimalRepairProperty.uerRepairBandwidth_eq {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hopt : HasUEROptimalRepairProperty C k h d e) (hhk : h ≤ k) :
    (d - 2 * e - k + h) * uerRepairBandwidth (C : Set (ν → (α → F))) h d e =
      d * h * Fintype.card α := by
  classical
  rcases hopt with ⟨hmds, hh, hkd, hdh, hrep⟩
  have hge := uerRepairBandwidth_cutSet_bound hmds hh hhk hkd hdh
  have hm_pos : 0 < d - 2 * e - k + h := by omega
  let S : Set ℕ := {B : ℕ | ∃ (E R : Set ν) (_ : Fintype R),
    E.ncard = h ∧ R.ncard = d ∧ Disjoint E R ∧
      uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e = B}
  have hE_le : h ≤ (Set.univ : Set ν).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  obtain ⟨E₀, -, hE₀⟩ := Set.exists_subset_card_eq hE_le
  have hR_le : d ≤ (Set.univ \ E₀ : Set ν).ncard := by
    rw [Set.ncard_sdiff (Set.subset_univ E₀) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, hE₀]
    omega
  obtain ⟨R₀, hR₀_sub, hR₀⟩ := Set.exists_subset_card_eq hR_le
  have hdisj₀ : Disjoint E₀ R₀ := by
    rw [Set.disjoint_iff]
    intro x ⟨hxE, hxR⟩
    exact (hR₀_sub hxR).2 hxE
  have hS_ne : S.Nonempty :=
    ⟨uerPairRepairBandwidth (C : Set (ν → (α → F))) E₀ R₀ e,
      E₀, R₀, inferInstance, hE₀, hR₀, hdisj₀, rfl⟩
  have hle_sup : uerRepairBandwidth (C : Set (ν → (α → F))) h d e ≤
      (d * h * Fintype.card α) / (d - 2 * e - k + h) := by
    rw [uerRepairBandwidth_def]
    refine csSup_le hS_ne ?_
    rintro B ⟨E, R, instR, hE, hR, hdisj, rfl⟩
    obtain ⟨β, huer, hbw⟩ := hrep E R hE hR hdisj
    have hinf_le : uerPairRepairBandwidth (C : Set (ν → (α → F))) E R e ≤ ∑ i : R, β i :=
      Nat.sInf_le ⟨β, huer, rfl⟩
    have hsum_eq : ∑ i : R, β i = (d * h * Fintype.card α) / (d - 2 * e - k + h) := by
      rw [← hbw, Nat.mul_div_cancel_left _ hm_pos]
    exact hinf_le.trans_eq hsum_eq
  have hle : (d - 2 * e - k + h) * uerRepairBandwidth (C : Set (ν → (α → F))) h d e ≤
      d * h * Fintype.card α :=
    (Nat.mul_le_mul_left _ hle_sup).trans (Nat.mul_div_le _ _)
  have hge' : d * h * Fintype.card α ≤
      (d - 2 * e - k + h) * uerRepairBandwidth (C : Set (ν → (α → F))) h d e := by
    simpa [mul_assoc] using hge
  exact le_antisymm hle hge'

/-- **Theorem 1 (Equality Characterization)** (`\label{bound2}`, Eq. (7) `\label{betai}`):
For any UER multi-node repair scheme of $1 \le h \le k$ failed nodes from $d \ge k + 2e$ helper
nodes with $h < k + 2e$ (so $d - 2e - k + h < d$), equality holds in the cut-set bound (4) if and
only if the number of symbols downloaded from every helper node $i \in \mathcal{R}$ satisfies
$(d - 2e - k + h) \beta_i = h l$ (i.e., $\beta_i = \frac{h l}{d - 2e - k + h}$). -/
theorem theorem_bound2_eq_iff {F ν α : Type*} [Field F] [Finite F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hmds : IsMDSArrayCode C k) (hh : 1 ≤ h) (hhk : h ≤ k) (hlt : h < k + 2 * e)
    (hkd : k + 2 * e ≤ d)
    {E R : Set ν} [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d)
    {β : R → ℕ} (hrep : HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β) :
    (d - 2 * e - k + h) * (∑ i : R, β i) = d * (h * Fintype.card α) ↔
      ∀ i : R, (d - 2 * e - k + h) * β i = h * Fintype.card α := by
  classical
  let β_ext : ν → ℕ := fun i ↦ if hi : i ∈ R then β ⟨i, hi⟩ else 0
  have hsum_eq : ∑ i : R, β i = ∑ i ∈ R.toFinset, β_ext i := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Set.mem_toFinset.mpr i.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ by simp [β_ext, i.2]
  have hR_card : R.toFinset.card = d := by rwa [Set.ncard_eq_toFinset_card'] at hR
  have hsub : ∀ T ∈ R.toFinset.powersetCard (d - 2 * e - k + h),
      h * Fintype.card α ≤ ∑ i ∈ T, β_ext i := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTR_fin, hT_card⟩
    have hTR : (T : Set ν) ⊆ R := fun x hx ↦ Set.mem_toFinset.mp (hTR_fin hx)
    have hT_ncard : (T : Set ν).ncard = d - 2 * e - k + h := by
      rwa [Set.ncard_coe_finset]
    have hlem := lemma_WDLT hmds hE hR hhk hkd hrep hTR hT_ncard
    have hsub_sum : ∑ i : (T : Set ν), β ⟨i.1, hTR i.2⟩ = ∑ i ∈ T, β_ext i := by
      refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by simp [β_ext, hTR i.2]
    exact hlem.trans_eq hsub_sum
  have hiff := subset_sum_cutSet_bound_and_eq_iff hR_card (by omega) (by omega) β_ext hsub
  rw [hsum_eq]
  constructor
  · intro heq i
    have hi_mem : i.1 ∈ R.toFinset := Set.mem_toFinset.mpr i.2
    have hval := hiff.2.2 (by omega) heq i.1 hi_mem
    simpa [β_ext, i.2] using hval
  · intro hall
    refine hiff.2.1 fun x hx ↦ ?_
    have hxR : x ∈ R := Set.mem_toFinset.mp hx
    simpa [β_ext, hxR] using hall ⟨x, hxR⟩

/-- **Boundary Counterexample to Necessity in Theorem 1 when $h = k + 2e$**
(`README.md#formalization-notes`):
When $h = k + 2e$ (so $e = 0$ and $h = k$, as in the paper's Example 2 parameters
$(n, k, h, d, e) = (6, 2, 2, 4, 0)$), we have $d - 2e - k + h = d = |\mathcal{R}|$, so no
$(d - 2e - k + h)$-subset of $\mathcal{R}$ omitting $i^*$ exists (line 331 of `MSR_CEM2.tex`).
Indeed, for any $(6, 2, l)$ MDS array code $\mathcal{C}$ with $l \ge 1$, repairing $h = 2$ failed
nodes $\mathcal{E} = \{0, 1\}$ from $d = 4$ helper nodes $\mathcal{R} = \{2, 3, 4, 5\}$ by
downloading the full node ($l$ symbols) from helper nodes $2$ and $3$ and $0$ symbols from helper
nodes $4$ and $5$ is a valid UER repair scheme (with $e = 0$) whose total bandwidth
$l + l + 0 + 0 = 2 l$ achieves equality in the cut-set bound (4)
$(d - 2e - k + h) \sum_{i \in \mathcal{R}} \beta_i = 4 \cdot (2 l) = d \cdot h \cdot l$,
even though the per-node downloads $\beta_i \in \{l, 0\}$ do not satisfy
$(d - 2e - k + h) \beta_i = 4 \beta_i = 2 l$. -/
theorem counterexample_theorem_bound2_boundary_h_eq_k_add_two_e
    {F α : Type*} [Field F] [Fintype α] [Nonempty α]
    {C : LinearArrayCode F (Fin 6) α} (hmds : IsMDSArrayCode C 2) :
    let E : Set (Fin 6) := {0, 1}
    let R : Set (Fin 6) := {2, 3, 4, 5}
    ∃ (β : R → ℕ),
      HasUERMultiNodeRepair (C : Set (Fin 6 → (α → F))) E R 0 β ∧
      (4 - 2 * 0 - 2 + 2) * (∑ i : R, β i) = 4 * (2 * Fintype.card α) ∧
      ¬(∀ i : R, (4 - 2 * 0 - 2 + 2) * β i = 2 * Fintype.card α) := by
  classical
  intro E R
  let S : Set (Fin 6) := {2, 3}
  have hS_sub : S ⊆ R := by
    intro x hx
    rcases hx with rfl | rfl <;> simp [R]
  have hS_card : S.ncard = 2 := by
    rw [Set.ncard_pair (by decide)]
  let β : R → ℕ := fun i ↦ if i.1 ∈ S then Fintype.card α else 0
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let download : ∀ i : R, (α → F) → (Fin (β i) → F) := fun i v k ↦
    if hi : i.1 ∈ S then
      v (eα.symm (Fin.cast (ite_eq_left hi) k))
    else
      (Fin.elim0 (Fin.cast (ite_eq_right hi) k))
  let recover : (∀ i : R, Fin (β i) → F) → (E → (α → F)) := fun recVec j a ↦
    let vS : S → (α → F) := fun s b ↦
      recVec ⟨s.1, hS_sub s.2⟩ (Fin.cast (ite_eq_left s.2).symm (eα b))
    ((hmds.equiv hS_card).symm vS).1 j.1 a
  have hdisj : Disjoint E R := by
    rw [Set.disjoint_iff]
    intro x ⟨hxE, hxR⟩
    rcases hxE with rfl | rfl <;> simp [R] at hxR
  have hrep : HasUERMultiNodeRepair (C : Set (Fin 6 → (α → F))) E R 0 β := by
    refine ⟨hdisj, download, recover, fun c hc err herr ↦ ?_⟩
    have herr0 : ∀ i : R, err i = 0 := by
      intro i
      by_contra hne
      have hne_set : {r : R | err r ≠ 0}.Nonempty := ⟨i, hne⟩
      have hpos : 1 ≤ {r : R | err r ≠ 0}.ncard := hne_set.ncard_pos
      omega
    have hvS : (fun s : S ↦ fun b : α ↦
        (download ⟨s.1, hS_sub s.2⟩ (c s.1) + err ⟨s.1, hS_sub s.2⟩)
          (Fin.cast (ite_eq_left s.2).symm (eα b))) = (fun s : S ↦ c s.1) := by
      ext s b
      simp [herr0, download, s.2]
    have hcode : (hmds.equiv hS_card).symm (fun s : S ↦ c s.1) = ⟨c, hc⟩ :=
      (hmds.equiv hS_card).symm_apply_apply ⟨c, hc⟩
    ext j a
    change (((hmds.equiv hS_card).symm (fun s : S ↦ fun b : α ↦
      (download ⟨s.1, hS_sub s.2⟩ (c s.1) + err ⟨s.1, hS_sub s.2⟩)
        (Fin.cast (ite_eq_left s.2).symm (eα b)))).1 j.1 a) = c j.1 a
    rw [hvS, hcode]
  have hsum : ∑ i : R, β i = 2 * Fintype.card α := by
    have hR_univ : (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩ =
        ({2, 3, 4, 5} : Finset (Fin 6)) := by
      ext x
      simp [R]
    calc
      ∑ i : R, β i = ∑ x ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩,
          (if x ∈ S then Fintype.card α else 0) := by
        rw [Finset.sum_map]
        rfl
      _ = ∑ x ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (if x ∈ S then Fintype.card α else 0) := by
        rw [hR_univ]
      _ = 2 * Fintype.card α := by
        simp [S]
        ring
  refine ⟨β, hrep, ?_, ?_⟩
  · omega
  · intro hall
    have h4R : (4 : Fin 6) ∈ R := by simp [R]
    have h4notS : (4 : Fin 6) ∉ S := by simp [S]
    have hval := hall ⟨4, h4R⟩
    simp only [β, ite_eq_right h4notS, mul_zero] at hval
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    omega

/-- **Boundary Counterexample to Cut-Set Lower Bound (4) when $h > k$**
(`README.md#formalization-notes`):
When $h > k$ (e.g., $(n, k, h, d, e) = (6, 1, 3, 3, 0)$, which satisfies $h = 3 \le r = 5$ and
$k + 2e = 1 \le d = 3 \le n - h = 3$), any single helper node already determines the entire
$(6, 1, l)$ MDS codeword, so $\mathcal{E} = \{0, 1, 2\}$ can be repaired from
$\mathcal{R} = \{3, 4, 5\}$ by downloading $l$ symbols from node $3$ and $0$ from nodes $4, 5$,
giving $(d - 2e - k + h) \sum_{i \in \mathcal{R}} \beta_i = 5 l < 9 l = d \cdot h \cdot l$. -/
theorem counterexample_theorem_bound2_boundary_h_gt_k
    {F α : Type*} [Field F] [Fintype α] [Nonempty α]
    {C : LinearArrayCode F (Fin 6) α} (hmds : IsMDSArrayCode C 1) :
    let E : Set (Fin 6) := {0, 1, 2}
    let R : Set (Fin 6) := {3, 4, 5}
    ∃ (β : R → ℕ),
      HasUERMultiNodeRepair (C : Set (Fin 6 → (α → F))) E R 0 β ∧
      (3 - 2 * 0 - 1 + 3) * (∑ i : R, β i) < 3 * (3 * Fintype.card α) := by
  classical
  intro E R
  let S : Set (Fin 6) := {3}
  have hS_sub : S ⊆ R := by
    intro x hx
    rcases hx with rfl
    simp [R]
  have hS_card : S.ncard = 1 := Set.ncard_singleton 3
  let β : R → ℕ := fun i ↦ if i.1 ∈ S then Fintype.card α else 0
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let download : ∀ i : R, (α → F) → (Fin (β i) → F) := fun i v k ↦
    if hi : i.1 ∈ S then
      v (eα.symm (Fin.cast (ite_eq_left hi) k))
    else
      (Fin.elim0 (Fin.cast (ite_eq_right hi) k))
  let recover : (∀ i : R, Fin (β i) → F) → (E → (α → F)) := fun recVec j a ↦
    let vS : S → (α → F) := fun s b ↦
      recVec ⟨s.1, hS_sub s.2⟩ (Fin.cast (ite_eq_left s.2).symm (eα b))
    ((hmds.equiv hS_card).symm vS).1 j.1 a
  have hdisj : Disjoint E R := by
    rw [Set.disjoint_iff]
    intro x ⟨hxE, hxR⟩
    rcases hxE with rfl | rfl | rfl <;> simp [R] at hxR
  have hrep : HasUERMultiNodeRepair (C : Set (Fin 6 → (α → F))) E R 0 β := by
    refine ⟨hdisj, download, recover, fun c hc err herr ↦ ?_⟩
    have herr0 : ∀ i : R, err i = 0 := by
      intro i
      by_contra hne
      have hne_set : {r : R | err r ≠ 0}.Nonempty := ⟨i, hne⟩
      have hpos : 1 ≤ {r : R | err r ≠ 0}.ncard := hne_set.ncard_pos
      omega
    have hvS : (fun s : S ↦ fun b : α ↦
        (download ⟨s.1, hS_sub s.2⟩ (c s.1) + err ⟨s.1, hS_sub s.2⟩)
          (Fin.cast (ite_eq_left s.2).symm (eα b))) = (fun s : S ↦ c s.1) := by
      ext s b
      simp [herr0, download, s.2]
    have hcode : (hmds.equiv hS_card).symm (fun s : S ↦ c s.1) = ⟨c, hc⟩ :=
      (hmds.equiv hS_card).symm_apply_apply ⟨c, hc⟩
    ext j a
    change (((hmds.equiv hS_card).symm (fun s : S ↦ fun b : α ↦
      (download ⟨s.1, hS_sub s.2⟩ (c s.1) + err ⟨s.1, hS_sub s.2⟩)
        (Fin.cast (ite_eq_left s.2).symm (eα b)))).1 j.1 a) = c j.1 a
    rw [hvS, hcode]
  have hsum : ∑ i : R, β i = Fintype.card α := by
    have hR_univ : (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩ =
        ({3, 4, 5} : Finset (Fin 6)) := by
      ext x
      simp [R]
    calc
      ∑ i : R, β i = ∑ x ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.val_injective⟩,
          (if x ∈ S then Fintype.card α else 0) := by
        rw [Finset.sum_map]
        rfl
      _ = ∑ x ∈ ({3, 4, 5} : Finset (Fin 6)), (if x ∈ S then Fintype.card α else 0) := by
        rw [hR_univ]
      _ = Fintype.card α := by
        simp [S]
  refine ⟨β, hrep, ?_⟩
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  omega

/-- Non-vacuity witness for `counterexample_theorem_bound2_boundary_h_gt_k`: over any field `F`
and sub-packetization index type `α`, the `(6, 1)` repetition array code is a `(6, 1)` MDS array
code. -/
theorem exists_mdsArrayCode_fin6_one (F α : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 6) α, IsMDSArrayCode C 1 := by
  let C : LinearArrayCode F (Fin 6) α :=
    { carrier := {c | ∀ i j : Fin 6, c i = c j}
      add_mem' := fun {c₁ c₂} h₁ h₂ i j ↦ by simp [h₁ i j, h₂ i j]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun a {c} hc i j ↦ by simp [hc i j] }
  refine ⟨C, by decide, fun s hs ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hs
  constructor
  · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    apply Subtype.ext
    ext i a
    have hx := congrFun (congrFun heq ⟨x, Set.mem_singleton x⟩) a
    have h1 := congrFun (hc₁ i x) a
    have h2 := congrFun (hc₂ i x) a
    exact h1.trans (hx.trans h2.symm)
  · intro v
    refine ⟨⟨fun _ ↦ v ⟨x, Set.mem_singleton x⟩, fun _ _ ↦ rfl⟩, ?_⟩
    ext ⟨y, hy⟩ a
    rcases Set.mem_singleton_iff.mp hy with rfl
    rfl

/-- Non-vacuity witness for `counterexample_theorem_bound2_boundary_h_eq_k_add_two_e`: over
$\mathbb{F}_7$ and any sub-packetization index type `α`, the linear evaluation array code
$c_{i, a} = u_a + i \cdot v_a$ is a `(6, 2)` MDS array code. -/
theorem exists_mdsArrayCode_fin6_two (α : Type*) :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ C : LinearArrayCode (ZMod 7) (Fin 6) α, IsMDSArrayCode C 2 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let φ : ((α → ZMod 7) × (α → ZMod 7)) →ₗ[ZMod 7] (Fin 6 → α → ZMod 7) :=
    { toFun := fun p i a ↦ p.1 a + (i.1 : ZMod 7) * p.2 a
      map_add' := fun p q ↦ by ext i a; simp; ring
      map_smul' := fun r p ↦ by ext i a; simp; ring }
  refine ⟨LinearMap.range φ, by decide, fun s hs ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hs
  have hcast_ne : ((y.1 : ZMod 7) - (x.1 : ZMod 7)) ≠ 0 := by
    intro h0
    have heq : (y.1 : ZMod 7) = (x.1 : ZMod 7) := sub_eq_zero.mp h0
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hxy (Fin.ext hv.symm)
  constructor
  · rintro ⟨_, ⟨p₁, rfl⟩⟩ ⟨_, ⟨p₂, rfl⟩⟩ heq
    apply Subtype.ext
    have hx := fun a ↦ congrFun (congrFun heq ⟨x, Set.mem_insert x _⟩) a
    have hy := fun a ↦ congrFun (congrFun heq ⟨y, Set.mem_insert_of_mem x rfl⟩) a
    ext i a
    have hxa := hx a
    have hya := hy a
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hxa hya ⊢
    have hdiff : ((y.1 : ZMod 7) - (x.1 : ZMod 7)) * (p₁.2 a - p₂.2 a) = 0 := by
      calc
        ((y.1 : ZMod 7) - (x.1 : ZMod 7)) * (p₁.2 a - p₂.2 a)
            = (p₁.1 a + (y.1 : ZMod 7) * p₁.2 a) - (p₂.1 a + (y.1 : ZMod 7) * p₂.2 a) -
              ((p₁.1 a + (x.1 : ZMod 7) * p₁.2 a) - (p₂.1 a + (x.1 : ZMod 7) * p₂.2 a)) := by
              ring
        _ = 0 := by rw [hya, hxa]; ring
    have hp2 : p₁.2 a = p₂.2 a := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcast_ne)
    have hp1 : p₁.1 a = p₂.1 a := by
      rw [hp2] at hxa
      exact add_right_cancel hxa
    rw [hp1, hp2]
  · intro w
    let d : ZMod 7 := (y.1 : ZMod 7) - (x.1 : ZMod 7)
    let u2 : α → ZMod 7 := fun a ↦
      d⁻¹ * (w ⟨y, Set.mem_insert_of_mem x rfl⟩ a - w ⟨x, Set.mem_insert x _⟩ a)
    let u1 : α → ZMod 7 := fun a ↦ w ⟨x, Set.mem_insert x _⟩ a - (x.1 : ZMod 7) * u2 a
    refine ⟨⟨φ (u1, u2), ⟨(u1, u2), rfl⟩⟩, ?_⟩
    ext ⟨z, hz⟩ a
    rcases Set.mem_insert_iff.mp hz with hzx | hz'
    · subst hzx; dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u1]; ring
    · have hzy : z = y := Set.mem_singleton_iff.mp hz'
      subst z
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u1, u2]
      have hmul : (y.1 : ZMod 7) * (d⁻¹ *
          (w ⟨y, Set.mem_insert_of_mem x rfl⟩ a - w ⟨x, Set.mem_insert x _⟩ a)) -
          (x.1 : ZMod 7) * (d⁻¹ *
          (w ⟨y, Set.mem_insert_of_mem x rfl⟩ a - w ⟨x, Set.mem_insert x _⟩ a)) =
          (d * d⁻¹) * (w ⟨y, Set.mem_insert_of_mem x rfl⟩ a - w ⟨x, Set.mem_insert x _⟩ a) := by
        dsimp only [d]; ring
      calc
        w ⟨x, Set.mem_insert x _⟩ a - (x.1 : ZMod 7) * u2 a + (y.1 : ZMod 7) * u2 a
            = w ⟨x, Set.mem_insert x _⟩ a +
                ((y.1 : ZMod 7) * u2 a - (x.1 : ZMod 7) * u2 a) := by ring
        _ = w ⟨x, Set.mem_insert x _⟩ a + (d * d⁻¹) *
              (w ⟨y, Set.mem_insert_of_mem x rfl⟩ a - w ⟨x, Set.mem_insert x _⟩ a) := by
            rw [hmul]
        _ = w ⟨y, Set.mem_insert_of_mem x rfl⟩ a := by
            rw [mul_inv_cancel₀ hcast_ne, one_mul]; ring

end Papers.arxiv_2309_15668
