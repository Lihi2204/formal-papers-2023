module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.NormalForm
public import Papers.arxiv_2305_03012.SystemCut

/-!
# Normal-Form Invariant and Norm Contraction for SystemCut(k, d)

This module proves Items 3 and 4 of Lemma 5 for the iterative
linear-system weight-reduction algorithm `SystemCut(k, d)` from Davi Castro-Silva,
*Quasirandom additive sets and Cayley hypergraphs* (`arXiv:2305.03012v1`, Section 3), proved
under standard Lean axioms:

1. **Green–Tao $d$-normal form invariant (`systemCut_item3`)**: for $d + 1 \le k$ and $s \ge 1$,
   the augmented linear system $\Phi_s \cup \{V_0\}$ is in $d$-normal form.
2. **One-step cut-type norm contraction (`systemCut_item4`)**: for $1 \le d$, $d + 1 \le k$,
   $1 \le s < \mathfrak{s_f}$, and any $1$-bounded function $f : G \to [-1, 1]$,
   $\|f\|_{\square(\Phi_s)}^{2^{d+2}} \le \|f\|_{\square(\Phi_{s+1})}$ via the
   conditional-expectation
   function $g$ from `\label{eq:fandg}`.

## Main declarations

* `Papers.arxiv_2305_03012.systemCut_item3`
* `Papers.arxiv_2305_03012.systemCut_item4`

## Source correspondence

* `unif_qsr.tex` (`arXiv:2305.03012v1`):
  * `\label{lem:properties}` (Items 3 and 4) and `\label{eq:fandg}`:
    `Papers.arxiv_2305_03012.systemCut_item3`, `Papers.arxiv_2305_03012.systemCut_item4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Ancestor Structure, Fingerprints, and $d$-Normal Form Invariant (Item 3) -/

section SystemCutNormalForm

private lemma exists_dualForm_of_mem_systemCutSeq {k d s : ℕ} (hdk : d + 1 ≤ k) (hs : 1 ≤ s)
    {φ : Finset (ℕ × ℕ)} (hφ : φ ∈ systemCutSeq k d s) :
    ∃ t < s, d < systemWeight k (systemCutSeq k d t) ∧
      ∃ ω ∈ puncturedCube (d + 1),
        φ = dualForm k d t (chooseHeavyForm k (systemCutSeq k d t)) ω := by
  induction s generalizing φ with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      rw [systemCutSeq_one_of_le hdk, mem_image] at hφ
      obtain ⟨ω, hω, rfl⟩ := hφ
      have h0 : d < systemWeight k (systemCutSeq k d 0) := by rw [systemWeight_def]; simp; omega
      have hchoose : chooseHeavyForm k (systemCutSeq k d 0) = baseVars k := by
        have hmem := chooseHeavyForm_mem (k := k) (systemCutSeq_nonempty k d 0)
        simpa using hmem
      exact ⟨0, Nat.zero_lt_one, h0, ω, hω, by rw [hchoose]⟩
    | succ s' =>
      by_cases hlt : d < systemWeight k (systemCutSeq k d (s' + 1))
      · rw [systemCutSeq_succ_of_lt hlt, mem_union] at hφ
        rcases hφ with her | himg
        · obtain ⟨t, ht, hwt, ω, hω, hφ_eq⟩ := ih (Nat.le_add_left 1 s') (mem_of_mem_erase her)
          exact ⟨t, Nat.lt_succ_of_lt ht, hwt, ω, hω, hφ_eq⟩
        · rw [mem_image] at himg
          obtain ⟨ω, hω, rfl⟩ := himg
          exact ⟨s' + 1, Nat.lt_succ_self _, hlt, ω, hω, rfl⟩
      · rw [systemCutSeq_succ_of_le (not_lt.mp hlt)] at hφ
        obtain ⟨t, ht, hwt, ω, hω, hφ_eq⟩ := ih (Nat.le_add_left 1 s') hφ
        exact ⟨t, Nat.lt_succ_of_lt ht, hwt, ω, hω, hφ_eq⟩

private lemma max_fst_eq_of_mem_systemCutSeq {k d : ℕ}
    {φ : Finset (ℕ × ℕ)} {t : ℕ} (hwt : d < systemWeight k (systemCutSeq k d t))
    {ω : Fin (d + 1) → Bool} (hω : ω ∈ puncturedCube (d + 1))
    (hφ_eq : φ = dualForm k d t (chooseHeavyForm k (systemCutSeq k d t)) ω) :
    (∃ i : Fin (d + 1), (t + 1, i.1 + 1) ∈ φ) ∧ ∀ v ∈ φ, v.1 ≤ t + 1 := by
  set ψ := chooseHeavyForm k (systemCutSeq k d t)
  have hψ_mem : ψ ∈ systemCutSeq k d t := chooseHeavyForm_mem (systemCutSeq_nonempty k d t)
  have hψ_wt : d + 1 ≤ formWeight k ψ := by
    have hfw : formWeight k ψ = systemWeight k (systemCutSeq k d t) :=
      formWeight_chooseHeavyForm (k := k) (systemCutSeq_nonempty k d t)
    omega
  have hdisj_ψ : Disjoint ψ (stepVars t d) :=
    disjoint_of_subset_left (subset_systemVars hψ_mem)
      (disjoint_systemVars_systemCutSeq_stepVars k d t)
  obtain ⟨i, hi⟩ := exists_true_of_mem_puncturedCube hω
  refine ⟨⟨i, hφ_eq ▸ (mem_dualForm_stepVar hψ_wt hdisj_ψ ω i).mpr hi⟩, fun v hv ↦ ?_⟩
  rw [hφ_eq] at hv
  have hv_un := dualForm_subset_union ω hv
  rw [mem_union] at hv_un
  rcases hv_un with hvψ | hv_step
  · have hv_prev := subset_baseVars_union_stepVars_of_mem_systemCutSeq hψ_mem hvψ
    rw [mem_union] at hv_prev
    rcases hv_prev with hb | hbi
    · have := (mem_baseVars.mp hb).1; omega
    · rw [mem_biUnion] at hbi
      obtain ⟨r, hr, hvr⟩ := hbi
      have hr_lt : r < t := mem_range.mp hr
      have := (mem_stepVars.mp hvr).1
      omega
  · have := (mem_stepVars.mp hv_step).1
    omega

private lemma not_mem_systemCutSeq_of_not_mem {k d t s : ℕ} (hts : t ≤ s)
    {φ : Finset (ℕ × ℕ)} (hv_bound : ∀ v ∈ φ, v.1 ≤ t)
    (hnot : φ ∉ systemCutSeq k d t) :
    φ ∉ systemCutSeq k d s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction m with
  | zero => exact hnot
  | succ m ih =>
    have hnot_m := ih (Nat.le_add_right t m)
    by_cases hwt : d < systemWeight k (systemCutSeq k d (t + m))
    · rw [← add_assoc t m 1, systemCutSeq_succ_of_lt hwt, mem_union]
      rintro (her | himg)
      · exact hnot_m (mem_of_mem_erase her)
      · rw [mem_image] at himg
        obtain ⟨ω, hω, heq⟩ := himg
        set ψ := chooseHeavyForm k (systemCutSeq k d (t + m))
        have hψ_mem : ψ ∈ systemCutSeq k d (t + m) :=
          chooseHeavyForm_mem (systemCutSeq_nonempty k d (t + m))
        have hψ_wt : d + 1 ≤ formWeight k ψ := by
          have hfw : formWeight k ψ = systemWeight k (systemCutSeq k d (t + m)) :=
            formWeight_chooseHeavyForm (k := k) (systemCutSeq_nonempty k d (t + m))
          omega
        have hdisj : Disjoint ψ (stepVars (t + m) d) :=
          disjoint_of_subset_left (subset_systemVars hψ_mem)
            (disjoint_systemVars_systemCutSeq_stepVars k d (t + m))
        obtain ⟨i, hi⟩ := exists_true_of_mem_puncturedCube hω
        have hv_in : (t + m + 1, i.1 + 1) ∈ φ :=
          heq ▸ (mem_dualForm_stepVar hψ_wt hdisj ω i).mpr hi
        have hle := hv_bound _ hv_in
        omega
    · rw [← add_assoc t m 1, systemCutSeq_succ_of_le (not_lt.mp hwt)]
      exact hnot_m

private lemma subform_ancestor_step {k d s : ℕ}
    (hwt : d < systemWeight k (systemCutSeq k d s))
    {φ : Finset (ℕ × ℕ)} (hφ : φ ∈ systemCutSeq k d (s + 1)) :
    ∃ ψ ∈ systemCutSeq k d s, φ ∩ baseVars k ⊆ ψ ∩ baseVars k ∧
      (∀ r < s, φ ∩ stepVars r d = ψ ∩ stepVars r d) ∧
      (φ ≠ ψ → ψ = chooseHeavyForm k (systemCutSeq k d s)) := by
  rw [systemCutSeq_succ_of_lt hwt, mem_union] at hφ
  rcases hφ with her | himg
  · exact ⟨φ, mem_of_mem_erase her, Subset.rfl, fun _ _ ↦ rfl, fun hne ↦ absurd rfl hne⟩
  · rw [mem_image] at himg
    obtain ⟨ω, _, rfl⟩ := himg
    set ψ := chooseHeavyForm k (systemCutSeq k d s)
    have hψ_mem : ψ ∈ systemCutSeq k d s := chooseHeavyForm_mem (systemCutSeq_nonempty k d s)
    have hψ_wt : d + 1 ≤ formWeight k ψ := by
      have hfw : formWeight k ψ = systemWeight k (systemCutSeq k d s) :=
        formWeight_chooseHeavyForm (k := k) (systemCutSeq_nonempty k d s)
      omega
    refine ⟨ψ, hψ_mem, ?_, ?_, fun _ ↦ rfl⟩
    · intro v hv
      exact (mem_dualForm_inter_baseVars hψ_wt ω).mp hv |>.1
    · intro r hr
      ext v
      simp only [mem_inter]
      constructor
      · rintro ⟨hv_dual, hvr⟩
        have hv_un := dualForm_subset_union ω hv_dual
        rw [mem_union] at hv_un
        rcases hv_un with hvψ | hv_step
        · exact ⟨hvψ, hvr⟩
        · have h1 := (mem_stepVars.mp hv_step).1
          have h2 := (mem_stepVars.mp hvr).1
          omega
      · rintro ⟨hvψ, hvr⟩
        refine ⟨?_, hvr⟩
        rw [dualForm_def_of_le hψ_wt, mem_union, mem_sdiff]
        refine Or.inl ⟨hvψ, fun himg_base ↦ ?_⟩
        rw [mem_image] at himg_base
        obtain ⟨i, _, rfl⟩ := himg_base
        have hb0 := (mem_baseVars.mp (inter_subset_right (heavyBaseElem_mem hψ_wt i))).1
        have hr1 := (mem_stepVars.mp hvr).1
        omega

private lemma subform_ancestor_le {k d t s : ℕ} (hts : t ≤ s)
    {φ : Finset (ℕ × ℕ)} (hφ : φ ∈ systemCutSeq k d s) :
    ∃ ψ ∈ systemCutSeq k d t, φ ∩ baseVars k ⊆ ψ ∩ baseVars k ∧
      (∀ r < t, φ ∩ stepVars r d = ψ ∩ stepVars r d) ∧
      (ψ ∈ systemCutSeq k d s → φ = ψ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction m generalizing φ with
  | zero => exact ⟨φ, hφ, Subset.rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | succ m ih =>
    by_cases hwt : d < systemWeight k (systemCutSeq k d (t + m))
    · have hφ' : φ ∈ systemCutSeq k d (t + m + 1) := by
        simpa [add_assoc] using hφ
      obtain ⟨ψ₁, hψ₁, hbase₁, hstep₁, hch₁⟩ := subform_ancestor_step hwt hφ'
      obtain ⟨ψ₀, hψ₀, hbase₀, hstep₀, hpersist₀⟩ := ih (Nat.le_add_right t m) hψ₁
      refine ⟨ψ₀, hψ₀, hbase₁.trans hbase₀, fun r hr ↦ ?_, fun hψ₀_end ↦ ?_⟩
      · exact (hstep₁ r (by omega)).trans (hstep₀ r hr)
      · have hψ₀_in_m : ψ₀ ∈ systemCutSeq k d (t + m) := by
          by_contra hnot_m
          have hv_bound : ∀ v ∈ ψ₀, v.1 ≤ t + m := by
            intro v hv
            have hv_sub := subset_baseVars_union_stepVars_of_mem_systemCutSeq hψ₀ hv
            rw [mem_union] at hv_sub
            rcases hv_sub with hb | hbi
            · have := (mem_baseVars.mp hb).1; omega
            · rw [mem_biUnion] at hbi
              obtain ⟨r, hr, hvr⟩ := hbi
              have := mem_range.mp hr
              have := (mem_stepVars.mp hvr).1
              omega
          exact not_mem_systemCutSeq_of_not_mem (Nat.le_succ (t + m)) hv_bound hnot_m hψ₀_end
        have hψ₁_eq : ψ₁ = ψ₀ := hpersist₀ hψ₀_in_m
        subst hψ₁_eq
        by_contra hne_φ
        have hch_eq := hch₁ hne_φ
        have hnot_next : ψ₁ ∉ systemCutSeq k d (t + m + 1) := by
          rw [systemCutSeq_succ_of_lt hwt, mem_union]
          rintro (her | himg)
          · exact (ne_of_mem_erase her) hch_eq
          · rw [mem_image] at himg
            obtain ⟨ω, hω, heq⟩ := himg
            have hψ_wt : d + 1 ≤ formWeight k (chooseHeavyForm k (systemCutSeq k d (t + m))) := by
              have hfw := formWeight_chooseHeavyForm (k := k) (systemCutSeq_nonempty k d (t + m))
              omega
            exact dualForm_ne_self hψ_wt hω (heq.trans hch_eq)
        exact hnot_next (by simpa [add_assoc] using hψ₀_end)
    · have hφ_prev : φ ∈ systemCutSeq k d (t + m) := by
        rwa [← add_assoc t m 1, systemCutSeq_succ_of_le (not_lt.mp hwt)] at hφ
      obtain ⟨ψ₀, hψ₀, hbase₀, hstep₀, hpersist₀⟩ := ih (Nat.le_add_right t m) hφ_prev
      refine ⟨ψ₀, hψ₀, hbase₀, hstep₀, fun hψ₀_end ↦ hpersist₀ ?_⟩
      rwa [← add_assoc t m 1, systemCutSeq_succ_of_le (not_lt.mp hwt)] at hψ₀_end

private def dualFingerprint (k d t : ℕ) (ψ : Finset (ℕ × ℕ)) (hψ : d + 1 ≤ formWeight k ψ)
    (ω : Fin (d + 1) → Bool) : Finset (ℕ × ℕ) :=
  ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = false).image (heavyBaseElem k d ψ hψ)) ∪
    ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true).image fun i ↦ (t + 1, i.1 + 1))

private lemma dualFingerprint_subset {k d t : ℕ} {ψ : Finset (ℕ × ℕ)}
    (hψ : d + 1 ≤ formWeight k ψ) (ω : Fin (d + 1) → Bool) :
    dualFingerprint k d t ψ hψ ω ⊆ dualForm k d t ψ ω := by
  rw [dualFingerprint, dualForm_def_of_le hψ]
  refine union_subset ?_ subset_union_right
  intro v hv
  rw [mem_image] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  have hi_false : ω i = false := (mem_filter.mp hi).2
  refine mem_union_left _ (mem_sdiff.mpr ⟨inter_subset_left (heavyBaseElem_mem hψ i), ?_⟩)
  intro hcontra
  rw [mem_image] at hcontra
  obtain ⟨j, hj, heq⟩ := hcontra
  have hij : j = i := heavyBaseElem_injective hψ heq
  subst hij
  have hi_true : ω j = true := (mem_filter.mp hj).2
  simp [hi_false] at hi_true

private lemma dualFingerprint_nonempty {k d t : ℕ} {ψ : Finset (ℕ × ℕ)}
    (hψ : d + 1 ≤ formWeight k ψ) (ω : Fin (d + 1) → Bool) :
    (dualFingerprint k d t ψ hψ ω).Nonempty := by
  rw [dualFingerprint]
  let i₀ : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  cases h : ω i₀ with
  | false =>
    exact Nonempty.mono subset_union_left
      ⟨heavyBaseElem k d ψ hψ i₀, mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩
  | true =>
    exact Nonempty.mono subset_union_right
      ⟨(t + 1, i₀.1 + 1), mem_image.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩

private lemma card_dualFingerprint {k d t : ℕ} {ψ : Finset (ℕ × ℕ)}
    (hψ : d + 1 ≤ formWeight k ψ) (ω : Fin (d + 1) → Bool) :
    #(dualFingerprint k d t ψ hψ ω) ≤ d + 1 := by
  rw [dualFingerprint]
  refine (card_union_le _ _).trans ?_
  have hc1 := card_image_le (f := heavyBaseElem k d ψ hψ)
    (s := Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = false)
  have hc2 := card_image_le (f := fun i : Fin (d + 1) ↦ (t + 1, i.1 + 1))
    (s := Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true)
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (d + 1))))
    (p := fun i ↦ ω i = true)
  have heq_false : (univ.filter fun i : Fin (d + 1) ↦ ¬(ω i = true)) =
      (univ.filter fun i : Fin (d + 1) ↦ ω i = false) := by
    ext i; simp
  rw [heq_false, card_univ, Fintype.card_fin] at hpart
  omega

private lemma mem_dualFingerprint_base {k d t : ℕ} {ψ : Finset (ℕ × ℕ)}
    {hψ : d + 1 ≤ formWeight k ψ} {ω : Fin (d + 1) → Bool} {j : Fin (d + 1)} (hj : ω j = false) :
    heavyBaseElem k d ψ hψ j ∈ dualFingerprint k d t ψ hψ ω := by
  rw [dualFingerprint, mem_union]
  exact Or.inl (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)

private lemma mem_dualFingerprint_step {k d t : ℕ} {ψ : Finset (ℕ × ℕ)}
    {hψ : d + 1 ≤ formWeight k ψ} {ω : Fin (d + 1) → Bool} {j : Fin (d + 1)} (hj : ω j = true) :
    (t + 1, j.1 + 1) ∈ dualFingerprint k d t ψ hψ ω := by
  rw [dualFingerprint, mem_union]
  exact Or.inr (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)

/-- Normal-form invariant of `SystemCut(k, d)`: for $d + 1 \le k$ and $s \ge 1$, the augmented
system $\Phi_s \cup \{V_0\}$ is in $d$-normal form. -/
theorem systemCut_item3 {k d s : ℕ} (hdk : d + 1 ≤ k) (hs : 1 ≤ s) :
    IsInNormalForm d (insert (baseVars k) (systemCutSeq k d s)) := by
  rw [isInNormalForm_iff]
  intro φ hφ
  rw [mem_insert] at hφ
  rcases hφ with rfl | hφ_seq
  · have hw0 : d + 1 ≤ formWeight k (baseVars k) := by simp [hdk]
    let σ : Finset (ℕ × ℕ) := Finset.univ.image (heavyBaseElem k d (baseVars k) hw0)
    have hσ_sub : σ ⊆ baseVars k := fun v hv ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact inter_subset_right (heavyBaseElem_mem hw0 i)
    have hσ_ne : σ.Nonempty :=
      ⟨heavyBaseElem k d (baseVars k) hw0 ⟨0, Nat.zero_lt_succ d⟩,
        mem_image.mpr ⟨⟨0, Nat.zero_lt_succ d⟩, mem_univ _, rfl⟩⟩
    refine ⟨σ, hσ_sub, hσ_ne, card_image_le.trans (by simp), fun χ hχ hne hsub ↦ ?_⟩
    rw [mem_insert] at hχ
    obtain ⟨ψ₁, hψ₁, hbase_sub, _, _⟩ := subform_ancestor_le hs (hχ.resolve_left hne)
    rw [systemCutSeq_one_of_le hdk, mem_image] at hψ₁
    obtain ⟨ω₀, hω₀, rfl⟩ := hψ₁
    obtain ⟨i, hi⟩ := exists_true_of_mem_puncturedCube hω₀
    have hv_in_σ : heavyBaseElem k d (baseVars k) hw0 i ∈ σ := mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have hv_in_dual := hbase_sub (mem_inter.mpr ⟨hsub hv_in_σ, hσ_sub hv_in_σ⟩)
    exact ((mem_dualForm_inter_baseVars hw0 ω₀).mp hv_in_dual).2 i hi rfl
  · obtain ⟨t, ht_lt_s, hwt_t, ω, hω, hφ_eq⟩ := exists_dualForm_of_mem_systemCutSeq hdk hs hφ_seq
    set ψ_t := chooseHeavyForm k (systemCutSeq k d t)
    have hψt_mem : ψ_t ∈ systemCutSeq k d t := chooseHeavyForm_mem (systemCutSeq_nonempty k d t)
    have hψt_wt : d + 1 ≤ formWeight k ψ_t := by
      have hfw : formWeight k ψ_t = systemWeight k (systemCutSeq k d t) :=
        formWeight_chooseHeavyForm (k := k) (systemCutSeq_nonempty k d t)
      omega
    have hdisj_ψt : Disjoint ψ_t (stepVars t d) :=
      disjoint_of_subset_left (subset_systemVars hψt_mem)
        (disjoint_systemVars_systemCutSeq_stepVars k d t)
    let σ := dualFingerprint k d t ψ_t hψt_wt ω
    refine ⟨σ, hφ_eq ▸ dualFingerprint_subset hψt_wt ω, dualFingerprint_nonempty hψt_wt ω,
      card_dualFingerprint hψt_wt ω, fun χ hχ hne hsub ↦ ?_⟩
    obtain ⟨i_pos, hi_pos⟩ := exists_true_of_mem_puncturedCube hω
    have hv_step_in_χ : (t + 1, i_pos.1 + 1) ∈ χ := hsub (mem_dualFingerprint_step hi_pos)
    rw [mem_insert] at hχ
    rcases hχ with rfl | hχ_seq
    · have h0 := (mem_baseVars.mp hv_step_in_χ).1; omega
    · obtain ⟨η, hη, hbase_η, hstep_η, hpersist_η⟩ :=
        subform_ancestor_le (by omega : t + 1 ≤ s) hχ_seq
      have hv_step_in_η : (t + 1, i_pos.1 + 1) ∈ η := by
        have hmem_inter : (t + 1, i_pos.1 + 1) ∈ χ ∩ stepVars t d :=
          mem_inter.mpr ⟨hv_step_in_χ, mem_stepVars.mpr ⟨rfl, by simp, by omega⟩⟩
        rw [hstep_η t (Nat.lt_succ_self t)] at hmem_inter
        exact (mem_inter.mp hmem_inter).1
      rw [systemCutSeq_succ_of_lt hwt_t, mem_union] at hη
      rcases hη with her | himg
      · have hv_old := subset_systemVars (k := k) (mem_of_mem_erase her) hv_step_in_η
        exact (disjoint_left.mp (disjoint_systemVars_systemCutSeq_stepVars k d t) hv_old)
          (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)
      · rw [mem_image] at himg
        obtain ⟨ω₁, _, rfl⟩ := himg
        have hω_eq : ω₁ = ω := by
          ext j
          cases hj : ω j with
          | false =>
            have hv_base_η : heavyBaseElem k d ψ_t hψt_wt j ∈
                dualForm k d t ψ_t ω₁ ∩ baseVars k :=
              hbase_η (mem_inter.mpr ⟨hsub (mem_dualFingerprint_base hj),
                inter_subset_right (heavyBaseElem_mem hψt_wt j)⟩)
            by_contra hj1
            exact ((mem_dualForm_inter_baseVars hψt_wt ω₁).mp hv_base_η).2 j
              (Bool.eq_true_of_not_eq_false hj1) rfl
          | true =>
            have hv_j_inter : (t + 1, j.1 + 1) ∈ χ ∩ stepVars t d :=
              mem_inter.mpr ⟨hsub (mem_dualFingerprint_step hj),
                mem_stepVars.mpr ⟨rfl, by simp, by omega⟩⟩
            rw [hstep_η t (Nat.lt_succ_self t)] at hv_j_inter
            exact (mem_dualForm_stepVar hψt_wt hdisj_ψt ω₁ j).mp (mem_inter.mp hv_j_inter).1
        subst hω_eq
        exact hne ((hpersist_η (hφ_eq ▸ hφ_seq)).trans hφ_eq.symm)

end SystemCutNormalForm

/-! ### Conditional-Expectation Contraction Step (Item 4) -/

section SystemCutContractionStep

private lemma expect_evalSubForm_eq_expect {V φ : Finset (ℕ × ℕ)} (hφV : φ ⊆ V) (hφne : φ.Nonempty)
    {G : Type*} [AddCommGroup G] [Fintype G] (H : G → ℝ) :
    (𝔼 x : ↥V → G, H (evalSubForm V φ x)) = 𝔼 z : G, H z := by
  obtain ⟨v₀, hv₀⟩ := hφne
  let i₀ : ↥V := ⟨v₀, hφV hv₀⟩
  let e := Equiv.piSplitAt i₀ (fun _ : ↥V ↦ G)
  rw [← Fintype.expect_equiv e.symm
    (fun p : G × ({j : ↥V // j ≠ i₀} → G) ↦ H (evalSubForm V φ (e.symm p)))
    (fun x : ↥V → G ↦ H (evalSubForm V φ x)) (fun _ ↦ rfl),
    ← univ_product_univ, expect_product, expect_comm]
  refine (expect_congr rfl fun y _ ↦ ?_).trans (Fintype.expect_const _)
  have hsum (a : G) :
      evalSubForm V φ (e.symm (a, y)) =
        a + ∑ j : {j : ↥V // j ≠ i₀}, if j.1.1 ∈ φ then y j else 0 := by
    rw [evalSubForm_def, Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ ↦ ?_)
    · simp [e, i₀, hv₀]
    · simp [e, j.2]
  simp_rw [hsum]
  exact Fintype.expect_equiv
    (Equiv.addRight (∑ j : {j : ↥V // j ≠ i₀}, if j.1.1 ∈ φ then y j else 0))
    (fun a ↦ H (a + ∑ j, if j.1.1 ∈ φ then y j else 0)) H fun _ ↦ rfl

private lemma fiber_cond_expect_evalSubForm {V ψ : Finset (ℕ × ℕ)} (hψV : ψ ⊆ V)
    (hψne : ψ.Nonempty) {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : (↥V → G) → ℝ} (hF : ∀ y, |F y| ≤ 1) :
    let g : G → ℝ := fun z ↦
      (Fintype.card G : ℝ) * 𝔼 y : ↥V → G, if evalSubForm V ψ y = z then F y else 0
    (∀ z : G, |g z| ≤ 1) ∧
      ∀ w : G → ℝ, (𝔼 x : ↥V → G, w (evalSubForm V ψ x) * F x) = 𝔼 z : G, w z * g z := by
  intro g
  have hcardG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hprob (z : G) :
      (𝔼 y : ↥V → G, if evalSubForm V ψ y = z then (1 : ℝ) else 0) =
        (Fintype.card G : ℝ)⁻¹ := by
    have heq := expect_evalSubForm_eq_expect hψV hψne (fun u : G ↦ if u = z then (1 : ℝ) else 0)
    rw [heq, Fintype.expect_eq_sum_div_card, sum_ite_eq', ite_eq_left (mem_univ z), one_div]
  refine ⟨fun z ↦ ?_, fun w ↦ ?_⟩
  · dsimp only [g]
    rw [abs_mul, abs_of_pos hcardG_pos]
    have habs : |𝔼 y : ↥V → G, if evalSubForm V ψ y = z then F y else 0| ≤
        𝔼 y : ↥V → G, if evalSubForm V ψ y = z then (1 : ℝ) else 0 := by
      refine (abs_expect_le _ _).trans (expect_le_expect fun y _ ↦ ?_)
      split_ifs
      · exact hF y
      · simp
    exact (mul_le_mul_of_nonneg_left habs hcardG_pos.le).trans_eq
      (by rw [hprob z, mul_inv_cancel₀ hcardG_pos.ne'])
  · dsimp only [g]
    rw [Fintype.expect_eq_sum_div_card (f := fun z : G ↦ w z * _)]
    simp_rw [← mul_assoc, mul_comm (w _) (Fintype.card G : ℝ), mul_assoc]
    rw [← mul_sum, mul_div_cancel_left₀ _ hcardG_pos.ne']
    simp_rw [mul_expect]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun y _ ↦ ?_
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]

private lemma injOn_filter_subtype {V : Finset (ℕ × ℕ)} {Ψ : Finset (Finset (ℕ × ℕ))}
    (hsub : ∀ φ ∈ Ψ, φ ⊆ V) :
    Set.InjOn (fun φ : Finset (ℕ × ℕ) ↦ univ.filter fun x : ↥V ↦ x.1 ∈ φ) Ψ := by
  intro φ₁ h₁ φ₂ h₂ heq
  dsimp only at heq
  ext v
  constructor <;> intro hv
  · have hm : (⟨v, hsub φ₁ h₁ hv⟩ : ↥V) ∈ univ.filter fun x : ↥V ↦ x.1 ∈ φ₁ :=
      mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [heq] at hm; exact (mem_filter.mp hm).2
  · have hm : (⟨v, hsub φ₂ h₂ hv⟩ : ↥V) ∈ univ.filter fun x : ↥V ↦ x.1 ∈ φ₂ :=
      mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [← heq] at hm; exact (mem_filter.mp hm).2

/-- Transfer of `IsInNormalForm` from subsets of $V \subseteq \mathbb{N} \times \mathbb{N}$ to
`Finset ↥V` via intersection with $V$. -/
private lemma isInNormalForm_subtype_image {V : Finset (ℕ × ℕ)} {s : ℕ}
    {Ψ : Finset (Finset (ℕ × ℕ))} (hsub : ∀ φ ∈ Ψ, φ ⊆ V) (hΨ : IsInNormalForm s Ψ) :
    IsInNormalForm s (Ψ.image fun φ ↦ univ.filter fun x : ↥V ↦ x.1 ∈ φ) := by
  let toSub : Finset (ℕ × ℕ) → Finset ↥V := fun φ ↦ univ.filter fun x : ↥V ↦ x.1 ∈ φ
  have hinj : Set.InjOn toSub Ψ := injOn_filter_subtype hsub
  rw [isInNormalForm_iff]
  intro φ' hφ'
  rw [mem_image] at hφ'
  obtain ⟨φ, hφ, rfl⟩ := hφ'
  obtain ⟨σ, hσφ, ⟨v₀, hv₀⟩, hσle, hσu⟩ := isInNormalForm_iff.mp hΨ φ hφ
  let σ' : Finset ↥V := toSub σ
  have hσ'_sub : σ' ⊆ toSub φ := fun x hx ↦
    mem_filter.mpr ⟨mem_univ _, hσφ (mem_filter.mp hx).2⟩
  have hσ'_ne : σ'.Nonempty :=
    ⟨⟨v₀, hsub φ hφ (hσφ hv₀)⟩, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩
  have hσ'_card : #σ' ≤ s + 1 := by
    have hcard_eq : #σ' = #σ := by
      refine card_bij (fun (x : ↥V) _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact (mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, hsub φ hφ (hσφ hv)⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
    rw [hcard_eq]
    exact hσle
  refine ⟨σ', hσ'_sub, hσ'_ne, hσ'_card, fun ψ' hψ' hne hsub' ↦ ?_⟩
  rw [mem_image] at hψ'
  obtain ⟨ψ, hψ, rfl⟩ := hψ'
  have hψne : ψ ≠ φ := fun he ↦ hne (he ▸ rfl)
  refine hσu ψ hψ hψne fun v hv ↦ ?_
  have hvV : v ∈ V := hsub φ hφ (hσφ hv)
  have hx : (⟨v, hvV⟩ : ↥V) ∈ toSub ψ := hsub' (mem_filter.mpr ⟨mem_univ _, hv⟩)
  exact (mem_filter.mp hx).2

/-- One-step system-cut norm contraction of `SystemCut(k, d)`: for $1 \le d$, $d + 1 \le k$,
$1$-bounded $f : G \to [-1, 1]$, and $1 \le s < \mathfrak{s_f}$,
$\|f\|_{\square(\Phi_s)}^{2^{d+2}} \le \|f\|_{\square(\Phi_{s+1})}$. -/
theorem systemCut_item4 {k d s : ℕ} (hd : 1 ≤ d) (hdk : d + 1 ≤ k) (hs : 1 ≤ s)
    (hstop : s < systemCutStop k d)
    {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    systemCutNorm k (systemCutSeq k d s) f ^ (2 ^ (d + 2)) ≤
      systemCutNorm k (systemCutSeq k d (s + 1)) f := by
  let _ : DecidableEq G := Classical.decEq G
  have hwt : d < systemWeight k (systemCutSeq k d s) := lt_systemCutStop_iff.mp hstop
  set Φ := systemCutSeq k d s
  set Φ' := systemCutSeq k d (s + 1)
  set V := systemVars k Φ
  set ψ := chooseHeavyForm k Φ
  have hΦ_ne : Φ.Nonempty := systemCutSeq_nonempty k d s
  have hψ_mem : ψ ∈ Φ := chooseHeavyForm_mem hΦ_ne
  have hψ_wt : d + 1 ≤ formWeight k ψ := by
    have hfw : formWeight k ψ = systemWeight k Φ := formWeight_chooseHeavyForm (k := k) hΦ_ne
    omega
  have hψV : ψ ⊆ V := subset_systemVars hψ_mem
  have hψ_ne : ψ.Nonempty := by
    have hcard_pos : 0 < #(ψ ∩ baseVars k) := by rw [← formWeight_def]; omega
    exact (card_pos.mp hcard_pos).mono inter_subset_left
  have hM_nonneg : 0 ≤ systemCutNorm k Φ' f :=
    systemCutNorm_nonneg k (systemCutSeq_nonempty k d (s + 1)) f
  set M := systemCutNorm k Φ' f
  have hcand_le : systemCutNorm k Φ f ≤ M ^ (((2 ^ (d + 2) : ℕ) : ℝ)⁻¹) := by
    rw [systemCutNorm_le_iff]
    intro u hu
    let S := 𝔼 x : ↥V → G, f (evalSubForm V (baseVars k) x) * ∏ φ ∈ Φ, u φ (evalSubForm V φ x)
    by_cases hS : S ≤ 0
    · exact hS.trans (Real.rpow_nonneg hM_nonneg _)
    · push Not at hS
      let F : (↥V → G) → ℝ := fun y ↦
        f (evalSubForm V (baseVars k) y) * ∏ φ ∈ Φ.erase ψ, u φ (evalSubForm V φ y)
      have hF_abs : ∀ y, |F y| ≤ 1 := fun y ↦ by
        dsimp only [F]
        rw [abs_mul, abs_prod]
        have hp : ∏ φ ∈ Φ.erase ψ, |u φ (evalSubForm V φ y)| ≤ 1 :=
          prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun φ hφ ↦ hu φ (mem_of_mem_erase hφ) _
        exact (mul_le_mul (hf _) hp (prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      let g : G → ℝ := fun z ↦
        (Fintype.card G : ℝ) * 𝔼 y : ↥V → G, if evalSubForm V ψ y = z then F y else 0
      obtain ⟨hg_abs, hg_id⟩ := fiber_cond_expect_evalSubForm hψV hψ_ne hF_abs
      have hS_eq : S = 𝔼 z : G, u ψ z * g z := by
        have h1 : S = 𝔼 x : ↥V → G, u ψ (evalSubForm V ψ x) * F x := by
          refine expect_congr rfl fun x _ ↦ ?_
          dsimp only [F]
          rw [← mul_prod_erase Φ (fun φ ↦ u φ (evalSubForm V φ x)) hψ_mem]
          ring
        exact h1.trans (hg_id (u ψ))
      have hcs : S ^ 2 ≤ 𝔼 x : ↥V → G, g (evalSubForm V ψ x) * F x := by
        rw [hS_eq]
        have hcs1 := expect_mul_sq_le_sq_mul_sq (univ : Finset G) (u ψ) g
        have hu_sq : (𝔼 z : G, u ψ z ^ 2) ≤ 1 :=
          expect_le univ_nonempty fun z _ ↦ by
            have := hu ψ hψ_mem z
            nlinarith [abs_le.mp this]
        have hsq_le : (𝔼 z : G, u ψ z * g z) ^ 2 ≤ 𝔼 z : G, g z ^ 2 :=
          hcs1.trans ((mul_le_mul_of_nonneg_right hu_sq
            (expect_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _))
        have hg_sq : (𝔼 z : G, g z ^ 2) = 𝔼 x : ↥V → G, g (evalSubForm V ψ x) * F x := by
          simpa [sq] using (hg_id g).symm
        exact hsq_le.trans_eq hg_sq
      have hg_unif : (𝔼 x : ↥V → G, g (evalSubForm V ψ x) * F x) ≤ realGowersNorm (d + 1) g := by
        have hbase_not : baseVars k ∉ Φ := by
          intro hmem
          obtain ⟨t, _, hwt_t, ω, hω, heq⟩ := exists_dualForm_of_mem_systemCutSeq hdk hs hmem
          obtain ⟨⟨i, hi⟩, _⟩ := max_fst_eq_of_mem_systemCutSeq hwt_t hω heq
          have h0 := (mem_baseVars.mp hi).1
          omega
        let Ψ := insert (baseVars k) Φ
        have hΨ_sub : ∀ φ ∈ Ψ, φ ⊆ V := by
          intro φ hφ
          rw [mem_insert] at hφ
          rcases hφ with rfl | hφ_in
          · exact baseVars_subset_systemVars k Φ
          · exact subset_systemVars hφ_in
        have hΨ_nf : IsInNormalForm d Ψ := systemCut_item3 hdk hs
        let toSub : Finset (ℕ × ℕ) → Finset ↥V := fun φ ↦ univ.filter fun x : ↥V ↦ x.1 ∈ φ
        have hinj : Set.InjOn toSub Ψ := injOn_filter_subtype hΨ_sub
        let wMap : Finset (ℕ × ℕ) → G → ℝ := fun φ ↦
          if φ = baseVars k then f else if φ = ψ then g else u φ
        let wSub : Finset ↥V → G → ℝ := fun φ' ↦
          if h : ∃ φ ∈ Ψ, toSub φ = φ' then wMap h.choose else fun _ ↦ 0
        have hwSub_eq {φ : Finset (ℕ × ℕ)} (hφ : φ ∈ Ψ) : wSub (toSub φ) = wMap φ := by
          have hex : ∃ χ ∈ Ψ, toSub χ = toSub φ := ⟨φ, hφ, rfl⟩
          simp only [wSub, dite_eq_left hex]
          obtain ⟨hχ_mem, hχ_eq⟩ := hex.choose_spec
          rw [hinj hχ_mem hφ hχ_eq]
        have hwSub_bd : ∀ φ' ∈ Ψ.image toSub, ∀ z, |wSub φ' z| ≤ 1 := by
          intro φ' hφ' z
          rw [mem_image] at hφ'
          obtain ⟨φ, hφ, rfl⟩ := hφ'
          rw [hwSub_eq hφ]
          dsimp only [wMap]
          split_ifs with h1 h2
          · exact hf z
          · exact hg_abs z
          · rw [mem_insert] at hφ
            exact hu φ (hφ.resolve_left h1) z
        have hψ_in_Ψ : ψ ∈ Ψ := mem_insert_of_mem hψ_mem
        have hψ'_in : toSub ψ ∈ Ψ.image toSub := mem_image_of_mem toSub hψ_in_Ψ
        have hlem4 := abs_expect_prod_evalLinearForm_le_realGowersNorm
          (isInNormalForm_subtype_image hΨ_sub hΨ_nf) hwSub_bd hψ'_in
        have hwSub_ψ : wSub (toSub ψ) = g := by
          rw [hwSub_eq hψ_in_Ψ]
          have hψ_ne_base : ψ ≠ baseVars k := fun he ↦ hbase_not (he ▸ hψ_mem)
          simp [wMap, hψ_ne_base]
        rw [hwSub_ψ] at hlem4
        have hexp_eq :
            (𝔼 x : ↥V → G, ∏ φ' ∈ Ψ.image toSub, wSub φ' (evalLinearForm φ' x)) =
              𝔼 x : ↥V → G, g (evalSubForm V ψ x) * F x := by
          refine expect_congr rfl fun x _ ↦ ?_
          rw [prod_image (fun a ha b hb hab ↦ hinj ha hb hab)]
          have heval_sub (φ : Finset (ℕ × ℕ)) :
              evalLinearForm (toSub φ) x = evalSubForm V φ x := by
            rw [evalLinearForm_def, evalSubForm_def, sum_filter]
          simp_rw [heval_sub]
          rw [prod_congr rfl fun φ hφ ↦ by rw [hwSub_eq hφ],
            prod_insert hbase_not]
          have hbase_w : wMap (baseVars k) = f := by simp [wMap]
          rw [hbase_w, ← mul_prod_erase Φ (fun φ ↦ wMap φ (evalSubForm V φ x)) hψ_mem]
          have hψ_ne_base : ψ ≠ baseVars k := fun he ↦ hbase_not (he ▸ hψ_mem)
          have hψ_w : wMap ψ = g := by simp [wMap, hψ_ne_base]
          have her_w : (∏ φ ∈ Φ.erase ψ, wMap φ (evalSubForm V φ x)) =
              ∏ φ ∈ Φ.erase ψ, u φ (evalSubForm V φ x) := by
            refine prod_congr rfl fun φ hφ ↦ ?_
            have h1 : φ ≠ ψ := ne_of_mem_erase hφ
            have h2 : φ ≠ baseVars k := fun he ↦ hbase_not (he ▸ mem_of_mem_erase hφ)
            simp [wMap, h1, h2]
          rw [hψ_w, her_w]
          dsimp only [F]
          ring
        rw [hexp_eq] at hlem4
        exact (le_abs_self _).trans hlem4
      have hg_pow_le_M : realGowersNorm (d + 1) g ^ (2 ^ (d + 1)) ≤ M := by
        rw [realGowersNorm_pow_eq_expect_mul_dualFun (Nat.le_add_left 1 d)]
        have hstep1 : (𝔼 z : G, g z * dualFun (d + 1) g z) =
            𝔼 xV : ↥V → G, F xV * dualFun (d + 1) g (evalSubForm V ψ xV) := by
          have := hg_id (dualFun (d + 1) g)
          calc
            (𝔼 z : G, g z * dualFun (d + 1) g z)
                = 𝔼 z : G, dualFun (d + 1) g z * g z :=
                  expect_congr rfl fun _ _ ↦ mul_comm _ _
            _ = 𝔼 xV : ↥V → G, dualFun (d + 1) g (evalSubForm V ψ xV) * F xV := this.symm
            _ = 𝔼 xV : ↥V → G, F xV * dualFun (d + 1) g (evalSubForm V ψ xV) :=
                  expect_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hstep1]
        have hVdisj : Disjoint V (stepVars s d) :=
          disjoint_systemVars_systemCutSeq_stepVars k d s
        let W := V ∪ stepVars s d
        have hW_sup : systemVars k Φ' ⊆ W := by
          rw [systemVars_def]
          refine union_subset ((baseVars_subset_systemVars k Φ).trans subset_union_left) ?_
          intro v hv
          obtain ⟨φ, hφ, hvφ⟩ := mem_biUnion.mp hv
          rw [show Φ' = _ from systemCutSeq_succ_of_lt hwt, mem_union] at hφ
          rcases hφ with her | himg
          · exact subset_union_left (subset_systemVars (mem_of_mem_erase her) hvφ)
          · rw [mem_image] at himg
            obtain ⟨ω, _, rfl⟩ := himg
            exact (dualForm_subset_union ω).trans
              (union_subset (hψV.trans subset_union_left) subset_union_right) hvφ
        let u' : Finset (ℕ × ℕ) → G → ℝ := fun φ ↦
          if φ ∈ Φ.erase ψ then u φ else g
        have hu'_bd : ∀ φ ∈ Φ', ∀ z, |u' φ z| ≤ 1 := by
          intro φ _ z
          dsimp only [u']
          split_ifs with hmem
          · exact hu φ (mem_of_mem_erase hmem) z
          · exact hg_abs z
        have hM_ge := le_systemCutNorm k Φ' f u' hu'_bd
        rw [← expect_evalSubForm_superset hW_sup f u'] at hM_ge
        refine le_of_eq_of_le ?_ hM_ge
        let eW : (↥W → G) ≃ (↥V → G) × (↥(stepVars s d) → G) :=
          { toFun x := (fun v ↦ x ⟨v.1, subset_union_left v.2⟩,
              fun w ↦ x ⟨w.1, subset_union_right w.2⟩)
            invFun p v :=
              if hv : v.1 ∈ V then p.1 ⟨v.1, hv⟩
              else p.2 ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩
            left_inv x := by
              ext v
              by_cases hv : v.1 ∈ V <;> simp [hv]
            right_inv p := by
              ext v
              · simp [v.2]
              · have hv : v.1 ∉ V := disjoint_left.mp hVdisj.symm v.2
                simp [hv] }
        rw [← Fintype.expect_equiv eW.symm
          (fun p ↦ f (evalSubForm W (baseVars k) (eW.symm p)) *
            ∏ φ ∈ Φ', u' φ (evalSubForm W φ (eW.symm p)))
          (fun x ↦ f (evalSubForm W (baseVars k) x) *
            ∏ φ ∈ Φ', u' φ (evalSubForm W φ x))
          (fun _ ↦ rfl), ← univ_product_univ, expect_product]
        refine expect_congr rfl fun xV _ ↦ ?_
        rw [dualFun_eq_expect_prod_dualForm hψ_wt hψV hVdisj g xV, mul_expect]
        refine expect_congr rfl fun xI _ ↦ ?_
        have heval_old {φ : Finset (ℕ × ℕ)} (hφ_sub : φ ⊆ V) :
            evalSubForm W φ (eW.symm (xV, xI)) = evalSubForm V φ xV := by
          rw [evalSubForm_eq_evalLinearForm_extend (hφ_sub.trans subset_union_left),
            evalSubForm_eq_evalLinearForm_extend hφ_sub, evalLinearForm_def, evalLinearForm_def]
          refine sum_congr rfl fun v hv ↦ ?_
          have hvV : v ∈ V := hφ_sub hv
          simp [eW, hvV]
        have hdisj_ψ : Disjoint ψ (stepVars s d) := disjoint_of_subset_left hψV hVdisj
        have hdisj_sets : Disjoint (Φ.erase ψ)
            ((puncturedCube (d + 1)).image (dualForm k d s ψ)) := by
          rw [disjoint_left]
          intro φ hφ_er hφ_img
          obtain ⟨ω, hω, rfl⟩ := mem_image.mp hφ_img
          obtain ⟨i, hi⟩ := exists_true_of_mem_puncturedCube hω
          have hv_old := subset_systemVars (k := k) (mem_of_mem_erase hφ_er)
            ((mem_dualForm_stepVar hψ_wt hdisj_ψ ω i).mpr hi)
          exact (disjoint_left.mp hVdisj hv_old) (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)
        rw [show Φ' = _ from systemCutSeq_succ_of_lt hwt, prod_union hdisj_sets,
          heval_old (baseVars_subset_systemVars k Φ)]
        have hprod1 : (∏ φ ∈ Φ.erase ψ, u' φ (evalSubForm W φ (eW.symm (xV, xI)))) =
            ∏ φ ∈ Φ.erase ψ, u φ (evalSubForm V φ xV) := by
          refine prod_congr rfl fun φ hφ ↦ ?_
          rw [heval_old (subset_systemVars (mem_of_mem_erase hφ))]
          exact congrFun (ite_eq_left_iff.mpr fun hn ↦ absurd hφ hn) _
        have hprod2 : (∏ φ ∈ (puncturedCube (d + 1)).image (dualForm k d s ψ),
            u' φ (evalSubForm W φ (eW.symm (xV, xI)))) =
            ∏ ω ∈ puncturedCube (d + 1),
              g (evalSubForm W (dualForm k d s ψ ω) (eW.symm (xV, xI))) := by
          rw [prod_image (fun ω₁ hω₁ ω₂ hω₂ heq ↦
            dualForm_injective_on_puncturedCube hψ_wt hdisj_ψ hω₁ hω₂ heq)]
          refine prod_congr rfl fun ω hω ↦ ?_
          have hnot_er : dualForm k d s ψ ω ∉ Φ.erase ψ :=
            disjoint_right.mp hdisj_sets (mem_image_of_mem _ hω)
          exact congrFun (ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot_er) _
        rw [hprod1, hprod2, ← mul_assoc]
        rfl
      have hS_pow : S ^ (2 ^ (d + 2)) ≤ M := by
        have h1 : S ^ 2 ≤ realGowersNorm (d + 1) g := hcs.trans hg_unif
        have h2 := pow_le_pow_left₀ (sq_nonneg S) h1 (2 ^ (d + 1))
        rw [← pow_mul, show 2 * 2 ^ (d + 1) = 2 ^ (d + 2) by ring] at h2
        exact h2.trans hg_pow_le_M
      have hr := Real.rpow_le_rpow (pow_nonneg hS.le _) hS_pow
        (by positivity : (0 : ℝ) ≤ ((2 ^ (d + 2) : ℕ) : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast hS.le (by positivity)] at hr
  have hpow := pow_le_pow_left₀ (systemCutNorm_nonneg k hΦ_ne f) hcand_le (2 ^ (d + 2))
  rwa [Real.rpow_inv_natCast_pow hM_nonneg (by positivity)] at hpow

end SystemCutContractionStep

end Papers.arxiv_2305_03012
