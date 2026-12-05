module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09139.EscapeAlgorithm

/-!
# Finite Termination of Algorithm 1.1 (`th:qm1p2`)

Formalization of Theorem `\label{th:qm1p2}` from Section 1 of Marc Stromberg, *A Class of
Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`, lines 365–382): uniform length
upper bound on any Algorithm 1.1 execution trace (`algTrace_length_le`), bounded-fuel runner
(`algRun`), and guaranteed finite termination (`exists_algRun_terminates`).

## Main declarations

- `algTrace_length_le`, `algRun`, `exists_algRun_terminates`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- `\label{th:qm1p2}` (lines 365–382): `algTrace_length_le`, `algRun`, `exists_algRun_terminates`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

section FiniteTermination

variable {m n : ℕ}

/-- **Theorem `th:qm1p2` — Uniform finite upper bound on execution trace length (lines 365–382)**:
every execution trace of Algorithm 1.1 has length at most
$(|\mathcal{F}(\mathcal{P})| + 1) \cdot 2(\dim(\mathcal{P}) + 1)$. -/
theorem algTrace_length_le {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) :
    seq.length ≤
      (({F : Set (EuclideanSpace ℝ (Fin n)) | IsFace (polyhedronOfMatrix A b) F}).ncard + 1) *
        (2 * (affineDim (polyhedronOfMatrix A b) + 1)) := by
  classical
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  let facesFin := hP.finite_faces.toFinset
  let faceAt (t : ℕ) := minimalFace (polyhedronOfMatrix A b) (seq[t]?.getD 0)
  have hfaceAt (t : ℕ) (ht : t < seq.length) :
      faceAt t = minimalFace (polyhedronOfMatrix A b) seq[t] := by
    simp [faceAt, List.getElem?_eq_getElem ht]
  let ascTimes := (Finset.range (seq.length - 1)).filter fun t ↦
    ∃ ht : t + 1 < seq.length, IsAscentStep A b ℰ p seq[t] seq[t + 1]
  have hasc_le_faces : ascTimes.card ≤ facesFin.card :=
    Finset.card_le_card_of_injOn faceAt
      (fun t ht ↦ by
        obtain ⟨_, ht1, _⟩ := Finset.mem_filter.mp ht
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, hfaceAt t (Nat.lt_of_succ_lt ht1)]
        exact hP.isFace_minimalFace (IsAlgTrace.mem_polyhedron hℰ hseq (Nat.lt_of_succ_lt ht1)))
      fun t₁ ht₁ t₂ ht₂ heq ↦ by
        obtain ⟨_, ht₁_lt, hasc₁⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨_, ht₂_lt, hasc₂⟩ := Finset.mem_filter.mp ht₂
        rw [hfaceAt t₁ (Nat.lt_of_succ_lt ht₁_lt), hfaceAt t₂ (Nat.lt_of_succ_lt ht₂_lt)] at heq
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_mem_minimalFace_of_isAscentStep hℰ hseq ht₁_lt hasc₁ hlt
            (Nat.lt_of_succ_lt ht₂_lt) (heq ▸ mem_minimalFace _ seq[t₂])
        · exact not_mem_minimalFace_of_isAscentStep hℰ hseq ht₂_lt hasc₂ hgt
            (Nat.lt_of_succ_lt ht₁_lt) (heq.symm ▸ mem_minimalFace _ seq[t₁])
  let nextAsc (t : ℕ) : WithTop ℕ := (ascTimes.filter (t ≤ ·)).min
  let targets : Finset (WithTop ℕ) := insert ⊤ (ascTimes.image fun u : ℕ ↦ (u : WithTop ℕ))
  have hmaps_targets : ∀ t ∈ Finset.range seq.length, nextAsc t ∈ targets := fun t _ ↦ by
    dsimp only [nextAsc, targets]
    cases hmin : (ascTimes.filter (t ≤ ·)).min with
    | top => exact Finset.mem_insert_self ⊤ _
    | coe a => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨a, (Finset.mem_filter.mp (Finset.mem_of_min hmin)).1, rfl⟩)
  have hno_asc_block : ∀ (a c : ℕ) (hc : c < seq.length), a ≤ c →
      (∀ s, a ≤ s → s < c → s ∉ ascTimes) →
      c - a ≤ 2 * affineDim (polyhedronOfMatrix A b) + 1 := fun a c hc hac hno ↦ by
    let dimAt (t : ℕ) := affineDim (faceAt t)
    have hdrop1 (u : ℕ) (hu1 : u + 1 < seq.length)
        (hdesc : IsDescentStep A b p seq[u] seq[u + 1]) : dimAt (u + 1) + 1 ≤ dimAt u := by
      dsimp only [dimAt]; rw [hfaceAt u (Nat.lt_of_succ_lt hu1), hfaceAt (u + 1) hu1]
      exact affineDim_lt_of_subset_ne hP (hP.isFace_minimalFace (IsAlgTrace.mem_polyhedron hℰ hseq
        hu1)) (hP.isFace_minimalFace (IsAlgTrace.mem_polyhedron hℰ hseq (Nat.lt_of_succ_lt hu1)))
        (minimalFace_nonempty _ seq[u + 1]) hdesc.2.2.subset hdesc.2.2.ne
    have hstep_drop : ∀ s, a ≤ s → s + 2 ≤ c → dimAt (s + 2) + 1 ≤ dimAt s := fun s has hsc ↦ by
      have hs1_lt : s + 1 < seq.length := by omega
      have hs2_lt : s + 2 < seq.length := by omega
      have hesP := IsAlgTrace.mem_polyhedron hℰ hseq (by omega : s < seq.length)
      have hes1P := IsAlgTrace.mem_polyhedron hℰ hseq hs1_lt
      have hnot_asc (u : ℕ) (hau : a ≤ u) (huc : u < c) (hu1 : u + 1 < seq.length)
          (hasc : IsAscentStep A b ℰ p seq[u] seq[u + 1]) : False :=
        hno u hau huc (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu1, hasc⟩)
      rcases algStep_cases hesP (hseq.2.2.2 s hs1_lt) with hdesc0 | hproj0 | hasc0
      · have h1 := hdrop1 s hs1_lt hdesc0
        rcases algStep_cases hes1P (hseq.2.2.2 (s + 1) hs2_lt) with hdesc1 | hproj1 | hasc1
        · have h2 := hdrop1 (s + 1) hs2_lt hdesc1
          rw [show s + 1 + 1 = s + 2 from rfl] at h2; omega
        · dsimp only [dimAt] at h1 ⊢
          rw [hfaceAt s (Nat.lt_of_succ_lt hs1_lt), hfaceAt (s + 1) hs1_lt] at h1
          rw [hfaceAt s (Nat.lt_of_succ_lt hs1_lt), hfaceAt (s + 2) hs2_lt, hproj1.2.2]; omega
        · exact False.elim (hnot_asc (s + 1) (by omega) (by omega) hs2_lt hasc1)
      · have hno_self := (hproj0.eq_affineHullProj_and_no_self_escape hesP).2
        rcases algStep_cases hes1P (hseq.2.2.2 (s + 1) hs2_lt) with hdesc1 | hproj1 | hasc1
        · exact absurd hdesc1.1 (by rw [hno_self]; exact hdesc1.2.1.symm)
        · exact absurd hproj1.1 (by rw [hno_self]; exact hproj1.2.1.symm)
        · exact False.elim (hnot_asc (s + 1) (by omega) (by omega) hs2_lt hasc1)
      · exact False.elim (hnot_asc s has (by omega) hs1_lt hasc0)
    have hrec : ∀ k : ℕ, a + 2 * k ≤ c → dimAt (a + 2 * k) + k ≤ dimAt a := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk; have h1 := ih (by omega); have h2 := hstep_drop (a + 2 * k) (by omega)
            (by omega); rw [show a + 2 * (k + 1) = a + 2 * k + 2 by omega]; omega
    have hk_half := hrec ((c - a) / 2) (by omega)
    have hda : dimAt a ≤ affineDim (polyhedronOfMatrix A b) := by
      have ha_lt : a < seq.length := lt_of_le_of_lt hac hc
      dsimp only [dimAt]; rw [hfaceAt a ha_lt]
      exact affineDim_mono
        (minimalFace_subset (isFace_self _) (IsAlgTrace.mem_polyhedron hℰ hseq ha_lt))
    omega
  have hfiber_le : ∀ w ∈ targets,
      ((Finset.range seq.length).filter fun t ↦ nextAsc t = w).card ≤
        2 * (affineDim (polyhedronOfMatrix A b) + 1) := fun w _ ↦ by
    let Fw := (Finset.range seq.length).filter fun t ↦ nextAsc t = w
    rcases Fw.eq_empty_or_nonempty with hempty | hne
    · change Fw.card ≤ _; rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · let a := Fw.min' hne; let c := Fw.max' hne
      have ha_mem := Fw.min'_mem hne; have hc_mem := Fw.max'_mem hne
      have hc_lt : c < seq.length := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
      have hdiff := hno_asc_block a c hc_lt (Fw.min'_le c hc_mem) fun s has hsc hs_asc ↦ by
        have hmin_le : nextAsc a ≤ (s : WithTop ℕ) :=
          Finset.min_le (Finset.mem_filter.mpr ⟨hs_asc, has⟩)
        rw [(Finset.mem_filter.mp ha_mem).2] at hmin_le
        cases w with
        | top => exact not_le_of_gt (WithTop.coe_lt_top s) hmin_le
        | coe u =>
            have hus : u ≤ s := WithTop.coe_le_coe.mp hmin_le
            have hcu := (Finset.mem_filter.mp (Finset.mem_of_min (Finset.mem_filter.mp hc_mem).2)).2
            omega
      calc Fw.card ≤ (Finset.Icc a c).card :=
            Finset.card_le_card fun t ht ↦ Finset.mem_Icc.mpr ⟨Fw.min'_le t ht, Fw.le_max' t ht⟩
        _ = c + 1 - a := Nat.card_Icc a c
        _ ≤ _ := by omega
  have htargets_le : targets.card ≤
      ({F : Set (EuclideanSpace ℝ (Fin n)) | IsFace (polyhedronOfMatrix A b) F}).ncard + 1 := by
    rw [Set.ncard_eq_toFinset_card _ hP.finite_faces]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans hasc_le_faces) 1)
  calc seq.length = (Finset.range seq.length).card := (Finset.card_range _).symm
    _ = ∑ w ∈ targets, ((Finset.range seq.length).filter fun t ↦ nextAsc t = w).card :=
        Finset.card_eq_sum_card_fiberwise hmaps_targets
    _ ≤ ∑ _ ∈ targets, (2 * (affineDim (polyhedronOfMatrix A b) + 1)) :=
        Finset.sum_le_sum hfiber_le
    _ = targets.card * (2 * (affineDim (polyhedronOfMatrix A b) + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ htargets_le

/-- Finite execution trace of Algorithm 1.1 of up to `fuel` steps starting from `e₀`. -/
noncomputable def algRun (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ : EuclideanSpace ℝ (Fin n)) : ℕ → List (EuclideanSpace ℝ (Fin n))
  | 0 => [e₀]
  | k + 1 => match algStep A b ℰ p e₀ with | some e₁ => e₀ :: algRun A b ℰ p e₁ k | none => [e₀]

private lemma algRun_ne_nil (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : algRun A b ℰ p e₀ k ≠ [] := by
  cases k with
  | zero => exact List.cons_ne_nil _ _
  | succ _ => dsimp only [algRun]; cases algStep A b ℰ p e₀ <;> exact List.cons_ne_nil _ _

private lemma algRun_getElem_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m)))
    (p e₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (algRun A b ℰ p e₀ k)[0]'(List.length_pos_of_ne_nil (algRun_ne_nil A b ℰ p e₀ k)) = e₀ := by
  cases k with | zero => rfl | succ _ => cases hs : algStep A b ℰ p e₀ <;> simp [algRun, hs]

private lemma algRun_steps {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (p e₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∀ (t : ℕ) (ht : t + 1 < (algRun A b ℰ p e₀ k).length),
      algStep A b ℰ p (algRun A b ℰ p e₀ k)[t] = some (algRun A b ℰ p e₀ k)[t + 1] := by
  induction k generalizing e₀ with
  | zero => intro t ht; simp [algRun] at ht
  | succ k ih =>
      intro t ht; cases hs : algStep A b ℰ p e₀ with
      | none => simp only [algRun, hs, List.length_singleton] at ht; omega
      | some e₁ =>
          have ht' : t + 1 < (e₀ :: algRun A b ℰ p e₁ k).length := by
            simpa only [algRun, hs] using ht
          have hstep : algStep A b ℰ p (e₀ :: algRun A b ℰ p e₁ k)[t] =
              some (e₀ :: algRun A b ℰ p e₁ k)[t + 1] := by
            cases t with
            | zero => exact hs.trans (congrArg some (algRun_getElem_zero A b ℰ p e₁ k).symm)
            | succ t' => exact ih e₁ t' (Nat.lt_of_succ_lt_succ ht')
          simpa only [algRun, hs] using hstep

private lemma algRun_term_or_length {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (p e₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algStep A b ℰ p ((algRun A b ℰ p e₀ k).getLast (algRun_ne_nil A b ℰ p e₀ k)) = none ∨
      (algRun A b ℰ p e₀ k).length = k + 1 := by
  induction k generalizing e₀ with
  | zero => exact Or.inr rfl
  | succ k ih =>
      cases hs : algStep A b ℰ p e₀ with
      | none => left; simp [algRun, hs]
      | some e₁ =>
          rcases ih e₁ with ht | hl
          · left; simpa [algRun, hs, List.getLast_cons (algRun_ne_nil A b ℰ p e₁ k)] using ht
          · right; simp [algRun, hs, hl]

/-- **Theorem `th:qm1p2` — Finite termination of Algorithm 1.1 (lines 365–382)**:
starting from any $p$-visible point $e_0 \in \mathcal{P}$ with any C1E scheme $\mathcal{E}$ (such as
`simpleEnumerator A b`), Algorithm 1.1 completes in at most
$(|\mathcal{F}(\mathcal{P})| + 1) \cdot 2(\dim(\mathcal{P}) + 1)$ steps at a terminal state
$e^*$ (`algStep A b ℰ p e* = none`), which is the unique nearest point of $\mathcal{P}$ to $p$
whenever $e^*$ remains $p$-visible (lines 353 and 356). -/
theorem exists_algRun_terminates {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hfull : affineDim (polyhedronOfMatrix A b) = n) (hℰ : IsC1EScheme A b ℰ)
    {p e₀ : EuclideanSpace ℝ (Fin n)} (hp : p ∉ polyhedronOfMatrix A b)
    (he₀ : e₀ ∈ polyhedronOfMatrix A b) (hvis : IsVisibleFrom (polyhedronOfMatrix A b) p e₀) :
    ∃ (seq : List (EuclideanSpace ℝ (Fin n))) (hne : seq ≠ []),
      IsAlgTrace A b ℰ p seq ∧
      seq[0]'(List.length_pos_of_ne_nil hne) = e₀ ∧
      algStep A b ℰ p (seq[seq.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
        zero_lt_one)) = none ∧
      (IsVisibleFrom (polyhedronOfMatrix A b) p
        (seq[seq.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)) →
        IsNearestPoint (polyhedronOfMatrix A b) p
          (seq[seq.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one))) := by
  let B :=
    (({F : Set (EuclideanSpace ℝ (Fin n)) | IsFace (polyhedronOfMatrix A b) F}).ncard + 1) *
      (2 * (affineDim (polyhedronOfMatrix A b) + 1))
  let seq := algRun A b ℰ p e₀ B
  have hne := algRun_ne_nil A b ℰ p e₀ B; have hhead := algRun_getElem_zero A b ℰ p e₀ B
  have hseq : IsAlgTrace A b ℰ p seq :=
    ⟨hne, hhead.symm ▸ he₀, hhead.symm ▸ hvis, algRun_steps p e₀ B⟩
  have hlen_le := algTrace_length_le hℰ hseq
  have hterm : algStep A b ℰ p (seq[seq.length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil hne) zero_lt_one)) = none := by
    rcases algRun_term_or_length p e₀ B with hlast | hlen
    · rwa [List.getLast_eq_getElem hne] at hlast
    · exact absurd hlen (by change seq.length ≠ B + 1; omega)
  exact ⟨seq, hne, hseq, hhead, hterm, fun hvis_last ↦
    isNearestPoint_of_algStep_eq_none hfull hp
      (IsAlgTrace.mem_polyhedron hℰ hseq (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one))
      hvis_last hℰ hterm⟩

end FiniteTermination

end Papers.arxiv_2302_09139
