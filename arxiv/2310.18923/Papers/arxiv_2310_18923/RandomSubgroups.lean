module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.RandomGenCR
public import Papers.arxiv_2310_18923.CountingReduced
public import Papers.arxiv_2310_18923.CountingIsom

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random Generation of Subgroups of `PSL(2, ℤ)`

Formalization of Section 5.3 (*Random subgroups of `PSL`*) of Bassino, Nicaud, and Weil, *Random
Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`),
proved under standard Lean axioms:

- Uniform random generation of labeled `PSL(2, ℤ)`-reduced graphs and finitely generated subgroups
  of `PSL(2, ℤ)` of a given combinatorial type $\tau$ (`randomLabeledReducedCombPMF`,
  `randomSubgroupCombPMF`), together with the cyclically reduced variant of Remark 5.2
  (`randomLabeledCRCombPMF`, `randomSubgroupCRCombPMF`).
- Uniform random generation of labeled `PSL(2, ℤ)`-reduced graphs and finitely generated subgroups
  of `PSL(2, ℤ)` of a given size $n \ge 2$ and isomorphism type $\sigma$ using the repaired
  Proposition 4.3 Case-3 parameters (`randomLabeledReducedIsomPMF`, `randomSubgroupIsomPMF`),
  together with the cyclically reduced variant (`randomLabeledCRIsomPMF`,
  `randomSubgroupCRIsomPMF`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped ENNReal MatrixGroups

/-! ### 1. Private Uniform `PMF` Helpers -/

private lemma uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e, PMF.uniformFintype_apply]
  · intro a _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (e.symm_apply_eq.mpr h).symm hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma uniformFintype_map_of_card_fiber {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [DecidableEq β] (f : α → β) {c : ℕ} (hc : 0 < c)
    (hfib : ∀ b : β, (Finset.univ.filter fun a ↦ f a = b).card = c) :
    (PMF.uniformFintype α).map f = PMF.uniformFintype β := by
  have hcard : Fintype.card α = Fintype.card β * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]; simp [hfib]
  ext b; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hsum : (∑ a : α, @ite ℝ≥0∞ (b = f a) (Classical.propDecidable _)
      (PMF.uniformFintype α a) 0) =
      (∑ a ∈ Finset.univ.filter fun a : α ↦ f a = b, (Fintype.card α : ℝ≥0∞)⁻¹) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : f a = b
      · simp [h, PMF.uniformFintype_apply]
      · simp [h, Ne.symm h]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hfib b, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Fintype.card β : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)) (ENNReal.natCast_ne_top _),
    one_mul]

private lemma sum_block_div_uniform {N lo m : ℕ} {A : Type*} {B : A → Type*} {γ : Type*}
    [Fintype A] [∀ a, Fintype (B a)] [DecidableEq γ] (hhi : lo + m * Fintype.card A ≤ N)
    (e : ∀ a : A, Fin m ≃ B a) (f : (Σ a : A, B a) → γ) (F : Fin N → PMF γ)
    (hF : ∀ (p : Fin N) (hp : lo ≤ p.1 ∧ p.1 < lo + m * Fintype.card A),
      have hA : 0 < Fintype.card A := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp; omega
      let _ : Nonempty A := Fintype.card_pos_iff.mp hA
      F p = (PMF.uniformFintype A).map
        (fun a ↦ f ⟨a, e a ⟨(p.1 - lo) / Fintype.card A,
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩⟩))
    (g : γ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ lo ≤ p.1 ∧ p.1 < lo + m * Fintype.card A),
      (N : ℝ≥0∞)⁻¹ * F p g) =
    ∑ x : (Σ a : A, B a), if g = f x then (N : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hc : 0 < Fintype.card A
  · have _ : Nonempty A := Fintype.card_pos_iff.mp hc
    let idx : Fin m × Fin (Fintype.card A) → Fin N := fun qr ↦
      ⟨lo + qr.1.1 * Fintype.card A + qr.2.1, by
        have h1 := Nat.mul_le_mul_right (Fintype.card A) qr.1.2
        have h2 := qr.2.2; nlinarith⟩
    have hbij :
        (∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ lo ≤ p.1 ∧ p.1 < lo + m * Fintype.card A),
          (N : ℝ≥0∞)⁻¹ * F p g) =
        ∑ qr : Fin m × Fin (Fintype.card A), (N : ℝ≥0∞)⁻¹ * F (idx qr) g := by
      symm; refine Finset.sum_nbij idx ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro qr _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [idx]; omega, ?_⟩
        have h1 := Nat.mul_le_mul_right (Fintype.card A) qr.1.2
        have h2 := qr.2.2; dsimp only [idx]; nlinarith
      · intro qr₁ _ qr₂ _ heq
        have hval := congr_arg Fin.val heq; dsimp only [idx] at hval
        have hsub : qr₁.1.1 * Fintype.card A + qr₁.2.1 =
            qr₂.1.1 * Fintype.card A + qr₂.2.1 := by omega
        have hq : qr₁.1.1 = qr₂.1.1 := by
          have h1 := congr_arg (· / Fintype.card A) hsub
          rw [mul_comm qr₁.1.1 _, mul_comm qr₂.1.1 _, Nat.mul_add_div hc, Nat.mul_add_div hc,
            Nat.div_eq_of_lt qr₁.2.2, Nat.div_eq_of_lt qr₂.2.2] at h1; omega
        exact Prod.ext (Fin.ext hq) (Fin.ext (by rw [hq] at hsub; omega))
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlo, hlt⟩
        have hq := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega : p.1 - lo < Fintype.card A * m)
        refine ⟨(⟨_, hq⟩, ⟨(p.1 - lo) % Fintype.card A, Nat.mod_lt _ hc⟩), Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [idx]
        have hdm := Nat.div_add_mod (p.1 - lo) (Fintype.card A); rw [mul_comm] at hdm; omega
    rw [hbij, Fintype.sum_prod_type]
    have hterm : ∀ (q : Fin m) (r : Fin (Fintype.card A)),
        (N : ℝ≥0∞)⁻¹ * F (idx (q, r)) g =
        (N : ℝ≥0∞)⁻¹ * ∑ a : A, if g = f ⟨a, e a q⟩ then (Fintype.card A : ℝ≥0∞)⁻¹ else 0 := by
      intro q r
      have hp : lo ≤ (idx (q, r)).1 ∧ (idx (q, r)).1 < lo + m * Fintype.card A := by
        have h1 := Nat.mul_le_mul_right (Fintype.card A) q.2; have h2 := r.2
        exact ⟨by dsimp only [idx]; omega, by dsimp only [idx]; nlinarith⟩
      have hdiv : ((idx (q, r)).1 - lo) / Fintype.card A = q.1 := by
        have hs : (idx (q, r)).1 - lo = Fintype.card A * q.1 + r.1 := by
          dsimp only [idx]; ring_nf; omega
        rw [hs, Nat.mul_add_div hc, Nat.div_eq_of_lt r.2, add_zero]
      rw [hF (idx (q, r)) hp, PMF.map_apply, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hqeq : (⟨((idx (q, r)).1 - lo) / Fintype.card A,
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin m) = q := Fin.ext hdiv
      rw [hqeq]; by_cases hgf : g = f ⟨a, e a q⟩ <;> simp [hgf, PMF.uniformFintype_apply]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (e a)]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hgf : g = f ⟨a, e a q⟩
    · simp only [hgf, ↓reduceIte, ← mul_assoc]
      rw [mul_right_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)) (ENNReal.natCast_ne_top _),
        one_mul]
    · simp [hgf]
  · have hc0 : Fintype.card A = 0 := by omega
    have _ : IsEmpty A := Fintype.card_eq_zero_iff.mp hc0
    have hfilt : Finset.univ.filter (fun p : Fin N ↦ lo ≤ p.1 ∧ p.1 < lo + m * Fintype.card A) =
        ∅ := by ext p; simp
    rw [hfilt, Finset.sum_empty, Fintype.sum_empty]

private lemma uniformFintype_single_block {N m : ℕ} {A γ : Type*} {B : A → Type*}
    [Fintype A] [Fintype γ] [Nonempty γ]
    (hN : N = m * Fintype.card A) (hNpos : 0 < N)
    (e : ∀ a, Fin m ≃ B a) (E : (Σ a, B a) ≃ γ) (F : Fin N → PMF γ)
    (hF : ∀ (p : Fin N),
      have hA : 0 < Fintype.card A := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hN; omega
      let _ : Nonempty A := Fintype.card_pos_iff.mp hA
      F p = (PMF.uniformFintype A).map
        (fun a ↦ E ⟨a, e a ⟨p.1 / Fintype.card A,
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; have := p.2; omega)⟩⟩)) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    (PMF.uniformFintype (Fin N)).bind F = PMF.uniformFintype γ := by
  classical
  have _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let _ : ∀ a, Fintype (B a) := fun a ↦ Fintype.ofEquiv (Fin m) (e a)
  have hcardγ : Fintype.card γ = N := by
    rw [← Fintype.card_congr E, Fintype.card_sigma]
    simp_rw [← Fintype.card_congr (e _), Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hN]
  ext g; rw [PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply, hcardγ]
  have hfilt : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun p : Fin N ↦ 0 ≤ p.1 ∧ p.1 < 0 + m * Fintype.card A) := by
    ext p; simp [← hN]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  rw [hfilt, sum_block_div_uniform (by omega) e E F (fun p _ ↦ by simpa using hF p) g,
    Finset.sum_eq_single (E.symm g)]
  · simp
  · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (E.symm_apply_eq.mpr h).symm hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma uniformFintype_three_blocks {N m₁ m₂ m₃ : ℕ} {A₁ A₂ A₃ γ : Type*}
    {B₁ : A₁ → Type*} {B₂ : A₂ → Type*} {B₃ : A₃ → Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃] [Fintype γ] [Nonempty γ]
    (hN : N = m₁ * Fintype.card A₁ + m₂ * Fintype.card A₂ + m₃ * Fintype.card A₃)
    (hNpos : 0 < N)
    (e₁ : ∀ a, Fin m₁ ≃ B₁ a) (e₂ : ∀ a, Fin m₂ ≃ B₂ a) (e₃ : ∀ a, Fin m₃ ≃ B₃ a)
    (E : ((Σ a, B₁ a) ⊕ (Σ a, B₂ a) ⊕ (Σ a, B₃ a)) ≃ γ) (F : Fin N → PMF γ)
    (hF₁ : ∀ (p : Fin N) (hp : p.1 < m₁ * Fintype.card A₁),
      have hA : 0 < Fintype.card A₁ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp; omega
      let _ : Nonempty A₁ := Fintype.card_pos_iff.mp hA
      F p = (PMF.uniformFintype A₁).map
        (fun a ↦ E (.inl ⟨a, e₁ a ⟨p.1 / Fintype.card A₁,
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩⟩)))
    (hF₂ : ∀ (p : Fin N)
        (hp : m₁ * Fintype.card A₁ ≤ p.1 ∧ p.1 < m₁ * Fintype.card A₁ + m₂ * Fintype.card A₂),
      have hA : 0 < Fintype.card A₂ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp; omega
      let _ : Nonempty A₂ := Fintype.card_pos_iff.mp hA
      F p = (PMF.uniformFintype A₂).map
        (fun a ↦ E (.inr (.inl ⟨a, e₂ a ⟨(p.1 - m₁ * Fintype.card A₁) / Fintype.card A₂,
          Nat.div_lt_of_lt_mul (by rw [mul_comm (Fintype.card A₂) m₂]; omega)⟩⟩))))
    (hF₃ : ∀ (p : Fin N) (hp : m₁ * Fintype.card A₁ + m₂ * Fintype.card A₂ ≤ p.1),
      have hA : 0 < Fintype.card A₃ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hN; have := p.2; omega
      let _ : Nonempty A₃ := Fintype.card_pos_iff.mp hA
      F p = (PMF.uniformFintype A₃).map
        (fun a ↦ E (.inr (.inr ⟨a, e₃ a
          ⟨(p.1 - (m₁ * Fintype.card A₁ + m₂ * Fintype.card A₂)) / Fintype.card A₃,
            Nat.div_lt_of_lt_mul
              (by rw [mul_comm (Fintype.card A₃) m₃]; have := p.2; omega)⟩⟩)))) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    (PMF.uniformFintype (Fin N)).bind F = PMF.uniformFintype γ := by
  classical
  have _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let _ : ∀ a, Fintype (B₁ a) := fun a ↦ Fintype.ofEquiv (Fin m₁) (e₁ a)
  let _ : ∀ a, Fintype (B₂ a) := fun a ↦ Fintype.ofEquiv (Fin m₂) (e₂ a)
  let _ : ∀ a, Fintype (B₃ a) := fun a ↦ Fintype.ofEquiv (Fin m₃) (e₃ a)
  let w₁ := m₁ * Fintype.card A₁
  let w₂ := m₂ * Fintype.card A₂
  let w₃ := m₃ * Fintype.card A₃
  have hcardγ : Fintype.card γ = N := by
    rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sigma, Fintype.card_sigma]
    simp_rw [← Fintype.card_congr (e₁ _), ← Fintype.card_congr (e₂ _),
      ← Fintype.card_congr (e₃ _), Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN]; ring
  ext g; rw [PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply, hcardγ]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  have hpart : (∑ p : Fin N, (N : ℝ≥0∞)⁻¹ * F p g) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ 0 ≤ p.1 ∧ p.1 < 0 + w₁), (N : ℝ≥0∞)⁻¹ * F p g) +
      ((∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ w₁ ≤ p.1 ∧ p.1 < w₁ + w₂),
        (N : ℝ≥0∞)⁻¹ * F p g) +
       (∑ p ∈ Finset.univ.filter (fun p : Fin N ↦ w₁ + w₂ ≤ p.1 ∧ p.1 < w₁ + w₂ + w₃),
        (N : ℝ≥0∞)⁻¹ * F p g)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun p : Fin N ↦ p.1 < w₁)]
    congr 1
    · congr 1; ext p; simp
    · rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun p : Fin N ↦ ¬ p.1 < w₁)) (p := fun p : Fin N ↦ p.1 < w₁ + w₂)]
      congr 1
      · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · congr 1; ext p; have := p.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h23 := (Fintype.sum_sum_type (f := fun y : (Σ a, B₂ a) ⊕ (Σ a, B₃ a) ↦
    if g = E (.inr y) then (N : ℝ≥0∞)⁻¹ else 0)).symm
  have h123 := (Fintype.sum_sum_type
    (f := fun z : (Σ a, B₁ a) ⊕ (Σ a, B₂ a) ⊕ (Σ a, B₃ a) ↦
      if g = E z then (N : ℝ≥0∞)⁻¹ else 0)).symm
  rw [hpart,
    sum_block_div_uniform (by omega) e₁ (fun x ↦ E (.inl x)) F
      (fun p hp ↦ by simpa using hF₁ p (by omega)) g,
    sum_block_div_uniform (by omega) e₂ (fun x ↦ E (.inr (.inl x))) F hF₂ g,
    sum_block_div_uniform (by omega) e₃ (fun x ↦ E (.inr (.inr x))) F (fun p hp ↦ hF₃ p hp.1) g,
    h23, h123, Finset.sum_eq_single (E.symm g)]
  · simp
  · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (E.symm_apply_eq.mpr h).symm hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Label-Forgetting Fiber Cardinality (`n!` Labelings per Subgroup) -/

private noncomputable def relabelSubgroup {V : Type*} {Γ : PSLGraph V} {r : V}
    (hΓ : Γ.IsReduced r) {n : ℕ} (e : V ≃ Finset.Icc 1 n) : LabeledReducedGraph n := by
  classical
  let mkE (f : V → Option V) (u : ℕ) :=
    if hu : u ∈ Finset.Icc 1 n then (f (e.symm ⟨u, hu⟩)).map (fun w ↦ (e w).1) else none
  have hme {f : V → Option V} {u : V} : mkE f (e u).1 = (f u).map (fun w ↦ (e w).1) := by
    dsimp only [mkE]; simp only [(e u).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]
  have his {f : V → Option V} {v : ℕ} (hv : v ∈ Finset.Icc 1 n) :
      (mkE f v).isSome = (f (e.symm ⟨v, hv⟩)).isSome := by dsimp only [mkE]; simp [hv]
  have hmk {f : V → Option V} {u v : ℕ} : mkE f u = some v ↔
      ∃ (hu : u ∈ Finset.Icc 1 n) (w : V), f (e.symm ⟨u, hu⟩) = some w ∧ (e w).1 = v := by
    dsimp only [mkE]; split_ifs with hu <;> simp [hu]
  have hred := (PSLGraph.isReduced_iff Γ r).mp hΓ
  have hne {v : ℕ} (hv : v ∈ Finset.Icc 1 n) (h : v ≠ (e r).1) : e.symm ⟨v, hv⟩ ≠ r :=
    fun e' ↦ h (by simpa using congr_arg (fun x ↦ (e x).1) e')
  exact
    { root := (e r).1, root_mem := (e r).2, aEdge := mkE Γ.aEdge, bEdge := mkE Γ.bEdge
      aEdge_mem := fun h ↦ let ⟨hu, w, _, hw⟩ := hmk.mp h; hw ▸ ⟨hu, (e w).2⟩
      bEdge_mem := fun h ↦ let ⟨hu, w, _, hw⟩ := hmk.mp h; hw ▸ ⟨hu, (e w).2⟩
      aEdge_symm := fun h ↦ let ⟨_, w, hw, h'⟩ := hmk.mp h
        h' ▸ hmk.mpr ⟨(e w).2, _, by simpa using Γ.aEdge_symm hw, by simp⟩
      bEdge_inj := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨_, _, hw₁, rfl⟩; rcases hmk.mp h₂ with ⟨_, _, hw₂, h2⟩
        cases e.injective (Subtype.ext h2.symm)
        exact congr_arg Subtype.val (e.symm.injective (Γ.bEdge_inj hw₁ hw₂))
      bEdge_tri := fun h₁ h₂ ↦ by
        rcases hmk.mp h₁ with ⟨_, _, hy, rfl⟩; rcases hmk.mp h₂ with ⟨_, z, hz, rfl⟩
        simp only [Subtype.coe_eta, e.symm_apply_apply] at hz
        exact hmk.mpr ⟨(e z).2, _, by simpa using Γ.bEdge_tri hy hz, by simp⟩
      connected := fun u hu v hv ↦ by
        have hmap : ∀ {x y : V}, Relation.ReflTransGen Γ.Adj x y →
            Relation.ReflTransGen (NatAdj (mkE Γ.aEdge) (mkE Γ.bEdge)) (e x).1 (e y).1 :=
          fun p ↦ p.rec .refl fun {_ _} _ hab ih ↦ .tail ih <| by
            rw [PSLGraph.adj_def] at hab; rw [natAdj_iff]
            rcases hab with h | h | h <;> simp [hme, h]
        simpa using hmap (((PSLGraph.isConnected_iff Γ).mp hred.1).2
          (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩))
      hasA := fun _ hv h ↦ his hv ▸ (PSLGraph.hasA_iff Γ _).mp (hred.2 _ (hne hv h)).1
      hasB := fun _ hv h ↦ ((PSLGraph.hasB_iff Γ _).mp (hred.2 _ (hne hv h)).2).elim
        (fun hb ↦ .inl (his hv ▸ hb))
        fun ⟨u, hbu⟩ ↦ .inr ⟨(e u).1, (e u).2, by rw [hme, hbu]; simp⟩ }

private noncomputable def relabelSubgroup_rootedIso {V : Type*} {Γ : PSLGraph V} {r : V}
    (hΓ : Γ.IsReduced r) {n : ℕ} (e : V ≃ Finset.Icc 1 n) : Γ.RootedIso r
      (relabelSubgroup hΓ e).toPSLGraph
      ⟨(relabelSubgroup hΓ e).root, (relabelSubgroup hΓ e).root_mem⟩ :=
  let go (v : V) (f : V → Option V) (o : Option (Finset.Icc 1 n)) (ho : o.map Subtype.val =
      if hu : (e v).1 ∈ Finset.Icc 1 n then (f (e.symm ⟨(e v).1, hu⟩)).map (fun w ↦ (e w).1)
      else none) : o = (f v).map e :=
    Option.map_injective Subtype.val_injective <| by
      rw [ho, Option.map_map]; simp only [(e v).2, ↓reduceDIte, Subtype.coe_eta, e.symm_apply_apply]
      rfl
  ⟨⟨e, fun v ↦ go v Γ.aEdge _ ((relabelSubgroup hΓ e).toPSLGraph_aEdge (e v)),
    fun v ↦ go v Γ.bEdge _ ((relabelSubgroup hΓ e).toPSLGraph_bEdge (e v))⟩, Subtype.ext rfl⟩

private noncomputable def rootedIsoOfEq {n : ℕ} {H : Subgroup PSL(2, ℤ)}
    (Γ : LabeledReducedGraph n) (hΓ : subgroupOfLabeled Γ = H) :
    (stallingsGraph H).RootedIso (stallingsRoot H) Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ :=
  ((subgroupOfLabeled_def Γ).symm.trans hΓ) ▸
    stallingsGraph_acceptedSubgroup Γ.toPSLGraph ⟨Γ.root, Γ.root_mem⟩ Γ.toPSLGraph_isReduced

private noncomputable def fiberEquivSubgroupOfLabeled {n : ℕ} (H : Subgroup PSL(2, ℤ)) :
    { Γ : LabeledReducedGraph n // subgroupOfLabeled Γ = H } ≃
      (StallingsVert H ≃ Finset.Icc 1 n) where
  toFun Γ := (rootedIsoOfEq Γ.1 Γ.2).toEquiv
  invFun e := ⟨relabelSubgroup (stallingsGraph_isReduced H) e, by
    ext g; rw [subgroupOfLabeled_def, mem_acceptedSubgroup_iff,
      ← walk_root_iff_of_rootedIso (relabelSubgroup_rootedIso (stallingsGraph_isReduced H) e),
      ← mem_iff_walk_stallingsGraph]⟩
  left_inv Γ := Subtype.ext <| by
    let ψ := rootedIsoOfEq Γ.1 Γ.2
    refine LabeledReducedGraph.ext_on_Icc (congr_arg Subtype.val ψ.map_root)
      (fun v hv ↦ ?_) (fun v hv ↦ ?_) <;> (dsimp only [relabelSubgroup]; simp only [hv,
        ↓reduceDIte])
    · have h := ψ.map_aEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at h
      rw [← Γ.1.toPSLGraph_aEdge ⟨v, hv⟩, h, Option.map_map]; rfl
    · have h := ψ.map_bEdge (ψ.toEquiv.symm ⟨v, hv⟩); rw [Equiv.apply_symm_apply] at h
      rw [← Γ.1.toPSLGraph_bEdge ⟨v, hv⟩, h, Option.map_map]; rfl
  right_inv e := by
    have _ := PSLGraph.RootedIso.subsingleton (stallingsGraph_isReduced H)
      (relabelSubgroup (stallingsGraph_isReduced H) e).toPSLGraph_isReduced
    exact congr_arg (fun φ ↦ φ.toEquiv)
      (Subsingleton.elim (rootedIsoOfEq _ _)
        (relabelSubgroup_rootedIso (stallingsGraph_isReduced H) e))

private lemma card_fiber_subgroupOfLabeled {n : ℕ} (H : Subgroup PSL(2, ℤ)) (hsz : HasSize H n)
    [Fintype { Γ : LabeledReducedGraph n // subgroupOfLabeled Γ = H }] :
    Fintype.card { Γ : LabeledReducedGraph n // subgroupOfLabeled Γ = H } = n.factorial := by
  classical
  rcases (hasSize_iff H n).mp hsz with ⟨hfg, hn⟩
  have _ : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  let ref : StallingsVert H ≃ Finset.Icc 1 n := Fintype.equivOfCardEq <| by
    rw [← PSLGraph.combType_n (stallingsGraph H), ← subgroupCombType_eq H hfg, hn,
      Fintype.card_coe, Nat.card_Icc]; omega
  let ePerm : (StallingsVert H ≃ Finset.Icc 1 n) ≃ Equiv.Perm (Finset.Icc 1 n) :=
    ⟨fun e ↦ ref.symm.trans e, fun σ ↦ ref.trans σ, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  rw [Fintype.card_congr ((fiberEquivSubgroupOfLabeled H).trans ePerm), Fintype.card_perm,
    Fintype.card_coe, Nat.card_Icc, show n + 1 - 1 = n by omega]

private lemma finite_of_hasSize_pred {n : ℕ} {P : LabeledReducedGraph n → Prop}
    {Q : Subgroup PSL(2, ℤ) → Prop} (hPQ : ∀ Γ, P Γ ↔ Q (subgroupOfLabeled Γ))
    (hsz : ∀ H, Q H → HasSize H n) : Finite { H : Subgroup PSL(2, ℤ) // Q H } := by
  classical
  refine Finite.of_surjective (fun Γ : { Γ : LabeledReducedGraph n // P Γ } ↦
    (⟨subgroupOfLabeled Γ.1, (hPQ Γ.1).mp Γ.2⟩ : { H : Subgroup PSL(2, ℤ) // Q H })) ?_
  rintro ⟨H, hQ⟩
  have hpos : 0 < Fintype.card { Γ : LabeledReducedGraph n // subgroupOfLabeled Γ = H } := by
    rw [card_fiber_subgroupOfLabeled H (hsz H hQ)]; exact Nat.factorial_pos n
  rcases Fintype.card_pos_iff.mp hpos with ⟨⟨Γ, hΓ⟩⟩
  exact ⟨⟨Γ, (hPQ Γ).mpr (hΓ.symm ▸ hQ)⟩, Subtype.ext hΓ⟩

private lemma uniformFintype_map_subgroupOfLabeled {n : ℕ} {P : LabeledReducedGraph n → Prop}
    {Q : Subgroup PSL(2, ℤ) → Prop} (hPQ : ∀ Γ, P Γ ↔ Q (subgroupOfLabeled Γ))
    (hsz : ∀ H, Q H → HasSize H n)
    [Fintype { Γ : LabeledReducedGraph n // P Γ }]
    (hne : Nonempty { Γ : LabeledReducedGraph n // P Γ })
    [Fintype { H : Subgroup PSL(2, ℤ) // Q H }] :
    let _ : Nonempty { Γ : LabeledReducedGraph n // P Γ } := hne
    let _ : Nonempty { H : Subgroup PSL(2, ℤ) // Q H } :=
      ⟨⟨subgroupOfLabeled hne.some.1, (hPQ hne.some.1).mp hne.some.2⟩⟩
    (PMF.uniformFintype { Γ : LabeledReducedGraph n // P Γ }).map
      (fun Γ ↦ (⟨subgroupOfLabeled Γ.1, (hPQ Γ.1).mp Γ.2⟩ : { H : Subgroup PSL(2, ℤ) // Q H })) =
    PMF.uniformFintype { H : Subgroup PSL(2, ℤ) // Q H } := by
  classical
  have _ : Nonempty { Γ : LabeledReducedGraph n // P Γ } := hne
  have _ : Nonempty { H : Subgroup PSL(2, ℤ) // Q H } :=
    ⟨⟨subgroupOfLabeled hne.some.1, (hPQ hne.some.1).mp hne.some.2⟩⟩
  refine uniformFintype_map_of_card_fiber _ (Nat.factorial_pos n) fun H ↦ ?_
  have e : { Γ : { Γ : LabeledReducedGraph n // P Γ } //
      (⟨subgroupOfLabeled Γ.1, (hPQ Γ.1).mp Γ.2⟩ : { H : Subgroup PSL(2, ℤ) // Q H }) = H } ≃
      { Γ : LabeledReducedGraph n // subgroupOfLabeled Γ = H.1 } :=
    ⟨fun ⟨⟨Γ, _⟩, h⟩ ↦ ⟨Γ, congr_arg Subtype.val h⟩,
      fun ⟨Γ, h⟩ ↦ ⟨⟨Γ, (hPQ Γ).mpr (h.symm ▸ H.2)⟩, Subtype.ext h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, card_fiber_subgroupOfLabeled H.1 (hsz H.1 H.2)]

private lemma subgroupOfLabeled_combType' {n : ℕ} (Γ : LabeledReducedGraph n) :
    subgroupCombType (subgroupOfLabeled Γ) (subgroupOfLabeled_fg Γ) = Γ.combType := by
  have _ : Finite (StallingsVert (subgroupOfLabeled Γ)) :=
    (stallingsGraph_finite_iff_fg _).mpr (subgroupOfLabeled_fg Γ)
  let _instF : Fintype (StallingsVert (subgroupOfLabeled Γ)) := Fintype.ofFinite _
  rw [subgroupCombType_eq, (rootedIsoOfEq Γ rfl).toIso.combType_eq, Γ.toPSLGraph_combType]

private lemma combType_iff_hasCombType {τ : CombType} (Γ : LabeledReducedGraph τ.n) :
    Γ.combType = τ ↔ HasCombType (subgroupOfLabeled Γ) τ := by
  rw [hasCombType_iff]
  exact ⟨fun h ↦ ⟨subgroupOfLabeled_fg Γ, (subgroupOfLabeled_combType' Γ).trans h⟩,
    fun ⟨_, h⟩ ↦ (subgroupOfLabeled_combType' Γ).symm.trans h⟩

private lemma hasCombType_iff_isStallingsCombType (H : Subgroup PSL(2, ℤ)) (τ : CombType) :
    HasCombType H τ ↔ IsStallingsCombType H τ := by
  rw [hasCombType_iff, isStallingsCombType_iff]
  constructor
  · rintro ⟨hfg, hτ⟩
    have hfin := (stallingsGraph_finite_iff_fg H).mpr hfg
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨hfin, by rw [← subgroupCombType_eq H hfg, hτ]⟩
  · rintro ⟨hfin, hτ⟩
    have hfg := (stallingsGraph_finite_iff_fg H).mp hfin
    let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
    exact ⟨hfg, by rw [subgroupCombType_eq H hfg]; exact hτ⟩

private lemma hasSize_of_hasCombType {H : Subgroup PSL(2, ℤ)} {τ : CombType}
    (h : HasCombType H τ) : HasSize H τ.n :=
  let ⟨hfg, hτ⟩ :=
    (hasCombType_iff H τ).mp h; (hasSize_iff H τ.n).mpr ⟨hfg, congr_arg CombType.n hτ⟩

private lemma subgroupOfLabeled_isCR_iff' {n : ℕ} (Γ : LabeledReducedGraph n) :
    (stallingsGraph (subgroupOfLabeled Γ)).IsCyclicallyReduced ↔ Γ.IsCyclicallyReduced := by
  have φ := rootedIsoOfEq Γ rfl
  have hA : (stallingsGraph (subgroupOfLabeled Γ)).HasA (stallingsRoot (subgroupOfLabeled Γ)) ↔
      Γ.rootHasA := by
    rw [PSLGraph.hasA_iff, Γ.rootHasA_iff_toPSLGraph, PSLGraph.hasA_iff, ← φ.map_root,
      φ.map_aEdge, Option.isSome_map]
  have hB : (stallingsGraph (subgroupOfLabeled Γ)).HasB (stallingsRoot (subgroupOfLabeled Γ)) ↔
      Γ.rootHasB := by
    rw [PSLGraph.hasB_iff, Γ.rootHasB_iff_toPSLGraph, PSLGraph.hasB_iff, ← φ.map_root,
      φ.map_bEdge, Option.isSome_map]
    refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv u, by rw [φ.map_bEdge, hu, Option.map_some]⟩,
      fun ⟨u, hu⟩ ↦ ⟨φ.toEquiv.symm u, ?_⟩⟩
    have h1 := φ.map_bEdge (φ.toEquiv.symm u); rw [Equiv.apply_symm_apply, hu] at h1
    rcases Option.map_eq_some_iff.mp h1.symm with ⟨w, hw, hwe⟩
    exact hw.trans (congr_arg some (φ.toEquiv.injective hwe))
  rw [LabeledReducedGraph.isCyclicallyReduced_iff, ← hA, ← hB, PSLGraph.isCyclicallyReduced_iff]
  have hred := (PSLGraph.isReduced_iff _ _).mp (stallingsGraph_isReduced (subgroupOfLabeled Γ))
  exact ⟨fun h ↦ h.2 _, fun ⟨ha, hb⟩ ↦ ⟨hred.1, fun v ↦ by
    classical exact if hv : v = stallingsRoot (subgroupOfLabeled Γ) then hv ▸ ⟨ha, hb⟩
      else hred.2 v hv⟩⟩

private lemma hasSize_subgroupOfLabeled {n : ℕ} (Γ : LabeledReducedGraph n) :
    HasSize (subgroupOfLabeled Γ) n :=
  (hasSize_iff _ _).mpr ⟨subgroupOfLabeled_fg Γ, by rw [subgroupOfLabeled_combType', Γ.combType_n]⟩

private def finEquivIcc (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun q := ⟨q.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, q.2⟩⟩
  invFun r := ⟨r.1 - 1, by have := Finset.mem_Icc.mp r.2; omega⟩
  left_inv q := Fin.ext (by dsimp only; omega)
  right_inv r := Subtype.ext (by have := Finset.mem_Icc.mp r.2; dsimp only; omega)

private lemma sCount_pos_n_pos {τ : CombType} (hs : 0 < sCount τ) : 0 < τ.n := by
  rcases Fintype.card_pos_iff.mp (sCount_def τ ▸ hs) with ⟨Δ⟩
  have hpos := Finset.card_pos.mpr Δ.1.verts_nonempty
  rwa [← WeakLabeledGraph.combType_n, Δ.2.2] at hpos

/-! ### 3. Random Generation for a Given Combinatorial Type (Section 5.3 & Remark 5.2) -/

/-- The set of subgroups of `PSL(2, ℤ)` of combinatorial type `τ` is finite. -/
theorem finite_hasCombType (τ : CombType) :
    Finite { H : Subgroup PSL(2, ℤ) // HasCombType H τ } :=
  finite_of_hasSize_pred (P := fun Γ : LabeledReducedGraph τ.n ↦ Γ.combType = τ)
    (fun Γ ↦ combType_iff_hasCombType Γ) (fun _ h ↦ hasSize_of_hasCombType h)

/-- The set of `PSL(2, ℤ)`-cyclically reduced subgroups of combinatorial type `τ` is finite. -/
theorem finite_isStallingsCombType_cr (τ : CombType) :
    Finite { H : Subgroup PSL(2, ℤ) //
      IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
  finite_of_hasSize_pred
    (P := fun Γ : LabeledReducedGraph τ.n ↦ Γ.combType = τ ∧ Γ.IsCyclicallyReduced)
    (fun Γ ↦ and_congr
      ((combType_iff_hasCombType Γ).trans (hasCombType_iff_isStallingsCombType _ _))
      (subgroupOfLabeled_isCR_iff' Γ).symm)
    (fun _ h ↦ hasSize_of_hasCombType ((hasCombType_iff_isStallingsCombType _ _).mpr h.1))

/-- Uniform random generator for labeled `PSL(2, ℤ)`-reduced graphs of combinatorial type `τ`
(`2 ≤ τ.n`, `0 < LCount τ`), implementing Steps (1)–(4) of Section 5.3. -/
noncomputable def randomLabeledReducedCombPMF (τ : CombType) (hn : 2 ≤ τ.n) (hL : 0 < LCount τ) :
    PMF { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } :=
  let _ : Nonempty (Fin (LCount τ)) := ⟨⟨0, hL⟩⟩
  let τA : CombType := ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩
  let τB : CombType := ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩
  let w₁ := τ.n * sCount τ
  let w₂ := (τ.l₂ + 1) * sCount τA
  (PMF.uniformFintype (Fin (LCount τ))).bind fun p ↦
    if hp₁ : p.1 < w₁ then
      have hs : 0 < sCount τ := by
        dsimp only [w₁] at hp₁; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp₁; omega
      have hq : p.1 / sCount τ < τ.n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp₁)
      (rcrgPMF τ hs).map fun Δ ↦
        ⟨Δ.toLabeledReduced ⟨p.1 / sCount τ + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq⟩⟩,
          Δ.toLabeledReduced_combType _⟩
    else if hp₂ : p.1 < w₁ + w₂ then
      have hsA : 0 < sCount τA := by
        dsimp only [w₁, w₂] at hp₁ hp₂
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp₂; omega
      have hq : (p.1 - w₁) / sCount τA < τ.l₂ + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      (rcrgPMF τA hsA).map fun Δ ↦
        let r := Δ.aLoops.orderIsoOfFin Δ.card_aLoops ⟨(p.1 - w₁) / sCount τA, hq⟩
        ⟨Δ.deleteALoop r.1 r.2, Δ.deleteALoop_combType r.1 r.2⟩
    else
      have hsum : LCount τ = w₁ + w₂ + (τ.l₃ + 1) * sCount τB :=
        prop_counting_subgroups_by_cb_type_L τ hn
      have hsB : 0 < sCount τB := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero, add_zero] at hsum
        have := p.2; omega
      have hq : (p.1 - w₁ - w₂) / sCount τB < τ.l₃ + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; have := p.2; omega)
      (rcrgPMF τB hsB).map fun Δ ↦
        let r := Δ.bLoops.orderIsoOfFin Δ.card_bLoops ⟨(p.1 - w₁ - w₂) / sCount τB, hq⟩
        ⟨Δ.deleteBLoop r.1 r.2, Δ.deleteBLoop_combType r.1 r.2⟩

/-- Correctness of `randomLabeledReducedCombPMF`: it produces the exact uniform distribution on
labeled `PSL(2, ℤ)`-reduced graphs of combinatorial type `τ`. -/
theorem randomLabeledReducedCombPMF_eq_uniform (τ : CombType) (hn : 2 ≤ τ.n) (hL : 0 < LCount τ) :
    let _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } :=
      Fintype.card_pos_iff.mp (LCount_def τ ▸ hL)
    randomLabeledReducedCombPMF τ hn hL =
      PMF.uniformFintype { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } := by
  have _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } :=
    Fintype.card_pos_iff.mp (LCount_def τ ▸ hL)
  let τA : CombType := ⟨τ.n, τ.k₂, τ.k₃, τ.l₂ + 1, τ.l₃⟩
  let τB : CombType := ⟨τ.n, τ.k₂, τ.k₃, τ.l₂, τ.l₃ + 1⟩
  let E := ((Equiv.sigmaEquivProd (LabeledCRGraph τ) (Finset.Icc 1 τ.n)).sumCongr
      (Equiv.refl _)).trans (labeledReducedDecompEquiv τ hn).symm
  have hN : LCount τ = τ.n * Fintype.card (LabeledCRGraph τ) +
      (τ.l₂ + 1) * Fintype.card (LabeledCRGraph τA) +
      (τ.l₃ + 1) * Fintype.card (LabeledCRGraph τB) := by
    rw [← sCount_def, ← sCount_def, ← sCount_def]; exact prop_counting_subgroups_by_cb_type_L τ hn
  dsimp only [randomLabeledReducedCombPMF]
  refine uniformFintype_three_blocks hN hL (fun _ ↦ finEquivIcc τ.n)
    (fun Δ ↦ (Δ.aLoops.orderIsoOfFin Δ.card_aLoops).toEquiv)
    (fun Δ ↦ (Δ.bLoops.orderIsoOfFin Δ.card_bLoops).toEquiv) E _
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp₁ : p.1 < τ.n * sCount τ := by rwa [sCount_def]
    dsimp only; split_ifs; rw [rcrgPMF_eq_uniform τ]; congr 1; funext Δ; apply Subtype.ext
    simp only [E, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaEquivProd_apply,
      labeledReducedDecompEquiv_symm_inl, finEquivIcc, Equiv.coe_fn_mk, sCount_def]
  · have hnp₁ : ¬ p.1 < τ.n * sCount τ := by rw [sCount_def]; omega
    have hp₂ : p.1 < τ.n * sCount τ + (τ.l₂ + 1) * sCount τA := by
      rw [sCount_def, sCount_def]; exact hp.2
    dsimp only; split_ifs; rw [rcrgPMF_eq_uniform τA]; congr 1; funext Δ; apply Subtype.ext
    simp only [E, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      labeledReducedDecompEquiv_symm_inr_inl, sCount_def]; rfl
  · have hnp₁ : ¬ p.1 < τ.n * sCount τ := by rw [sCount_def]; omega
    have hnp₂ : ¬ p.1 < τ.n * sCount τ + (τ.l₂ + 1) * sCount τA := by
      rw [sCount_def, sCount_def]; omega
    dsimp only; split_ifs; rw [rcrgPMF_eq_uniform τB]; congr 1; funext Δ; apply Subtype.ext
    simp only [E, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      labeledReducedDecompEquiv_symm_inr_inr, sCount_def, Nat.sub_sub]; rfl

/-- Uniform random generator for finitely generated subgroups of `PSL(2, ℤ)` of combinatorial type
`τ` (`2 ≤ τ.n`, `0 < LCount τ`), obtained by drawing a labeled reduced graph and forgetting its
vertex labeling (Section 5.3). -/
noncomputable def randomSubgroupCombPMF (τ : CombType) (hn : 2 ≤ τ.n) (hL : 0 < LCount τ) :
    PMF { H : Subgroup PSL(2, ℤ) // HasCombType H τ } :=
  (randomLabeledReducedCombPMF τ hn hL).map fun Γ ↦
    ⟨subgroupOfLabeled Γ.1, (combType_iff_hasCombType Γ.1).mp Γ.2⟩

/-- Correctness of `randomSubgroupCombPMF`: forgetting vertex labels produces the exact uniform
distribution on subgroups of `PSL(2, ℤ)` of combinatorial type `τ`. -/
theorem randomSubgroupCombPMF_eq_uniform (τ : CombType) (hn : 2 ≤ τ.n) (hL : 0 < LCount τ)
    [Fintype { H : Subgroup PSL(2, ℤ) // HasCombType H τ }] :
    let _ : Nonempty { H : Subgroup PSL(2, ℤ) // HasCombType H τ } :=
      (Nat.card_pos_iff.mp (by
        rw [← HCount_def]; have h := LCount_eq_factorial_mul_HCount τ
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega)).1
    randomSubgroupCombPMF τ hn hL =
      PMF.uniformFintype { H : Subgroup PSL(2, ℤ) // HasCombType H τ } := by
  have _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ } :=
    Fintype.card_pos_iff.mp (LCount_def τ ▸ hL)
  rw [randomSubgroupCombPMF, randomLabeledReducedCombPMF_eq_uniform τ hn hL]
  exact uniformFintype_map_subgroupOfLabeled
    (P := fun Γ : LabeledReducedGraph τ.n ↦ Γ.combType = τ)
    (Q := fun H : Subgroup PSL(2, ℤ) ↦ HasCombType H τ)
    (fun Γ ↦ combType_iff_hasCombType Γ)
    (fun _ h ↦ hasSize_of_hasCombType h) inferInstance

/-- **Remark 5.2**: uniform random generator for labeled `PSL(2, ℤ)`-cyclically reduced graphs of
combinatorial type `τ` (`0 < sCount τ`). -/
noncomputable def randomLabeledCRCombPMF (τ : CombType) (hs : 0 < sCount τ) :
    PMF { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } :=
  have hpos : 0 < τ.n * sCount τ := Nat.mul_pos (sCount_pos_n_pos hs) hs
  let _ : Nonempty (Fin (τ.n * sCount τ)) := ⟨⟨0, hpos⟩⟩
  (PMF.uniformFintype (Fin (τ.n * sCount τ))).bind fun p ↦
    have hq : p.1 / sCount τ < τ.n := Nat.div_lt_of_lt_mul (Nat.mul_comm τ.n (sCount τ) ▸ p.2)
    (rcrgPMF τ hs).map fun Δ ↦
      ⟨Δ.toLabeledReduced ⟨p.1 / sCount τ + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq⟩⟩,
        Δ.toLabeledReduced_combType _,
        (LabeledReducedGraph.isCyclicallyReduced_iff _).mpr
          ⟨Δ.toLabeledReduced_rootHasA _, Δ.toLabeledReduced_rootHasB _⟩⟩

/-- Correctness of `randomLabeledCRCombPMF` (Remark 5.2). -/
theorem randomLabeledCRCombPMF_eq_uniform (τ : CombType) (hs : 0 < sCount τ) :
    let _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } :=
      Fintype.card_pos_iff.mp (by
        rw [← LCountCR_def, LCountCR_eq]
        have ⟨Δ⟩ := Fintype.card_pos_iff.mp (sCount_def τ ▸ hs)
        have hn : 0 < τ.n := by
          have hp := Finset.card_pos.mpr Δ.1.verts_nonempty
          rwa [← WeakLabeledGraph.combType_n, Δ.2.2] at hp
        exact Nat.mul_pos hn hs)
    randomLabeledCRCombPMF τ hs =
      PMF.uniformFintype
        { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } := by
  have hpos : 0 < τ.n * sCount τ := Nat.mul_pos (sCount_pos_n_pos hs) hs
  have _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } :=
    Fintype.card_pos_iff.mp (by rw [← LCountCR_def, LCountCR_eq]; exact hpos)
  let e0 : { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.rootHasA ∧ Γ.rootHasB } ≃
      { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } :=
    Equiv.subtypeEquivRight fun Γ ↦ and_congr_right fun _ ↦ Γ.isCyclicallyReduced_iff.symm
  let E := ((Equiv.sigmaEquivProd (LabeledCRGraph τ) (Finset.Icc 1 τ.n)).trans
    (labeledReducedEquivCR τ).symm).trans e0
  dsimp only [randomLabeledCRCombPMF]
  refine uniformFintype_single_block (by rw [sCount_def]) hpos (fun _ ↦ finEquivIcc τ.n) E _
    fun p ↦ ?_
  rw [rcrgPMF_eq_uniform τ hs]; congr 1; funext Δ; apply Subtype.ext
  simp only [E, e0, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Equiv.sigmaEquivProd_apply, labeledReducedEquivCR_symm_apply, finEquivIcc, Equiv.coe_fn_mk,
    sCount_def]

/-- **Remark 5.2**: uniform random generator for `PSL(2, ℤ)`-cyclically reduced subgroups of
combinatorial type `τ` (`0 < sCount τ`). -/
noncomputable def randomSubgroupCRCombPMF (τ : CombType) (hs : 0 < sCount τ) :
    PMF { H : Subgroup PSL(2, ℤ) //
      IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
  (randomLabeledCRCombPMF τ hs).map fun Γ ↦
    ⟨subgroupOfLabeled Γ.1,
      (hasCombType_iff_isStallingsCombType _ _).mp ((combType_iff_hasCombType Γ.1).mp Γ.2.1),
      (subgroupOfLabeled_isCR_iff' Γ.1).mpr Γ.2.2⟩

/-- Correctness of `randomSubgroupCRCombPMF` (Remark 5.2). -/
theorem randomSubgroupCRCombPMF_eq_uniform (τ : CombType) (hs : 0 < sCount τ)
    [Fintype { H : Subgroup PSL(2, ℤ) //
      IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced }] :
    let _ : Nonempty { H : Subgroup PSL(2, ℤ) //
        IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
      (Nat.card_pos_iff.mp (by
        rw [← HCountCR_def]
        have h := (LCountCR_eq τ).symm.trans (LCountCR_eq_factorial_mul_HCountCR τ)
        have ⟨Δ⟩ := Fintype.card_pos_iff.mp (sCount_def τ ▸ hs)
        have hn : 0 < τ.n := by
          have hp := Finset.card_pos.mpr Δ.1.verts_nonempty
          rwa [← WeakLabeledGraph.combType_n, Δ.2.2] at hp
        have hpos := Nat.mul_pos hn hs
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega)).1
    randomSubgroupCRCombPMF τ hs =
      PMF.uniformFintype { H : Subgroup PSL(2, ℤ) //
        IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced } := by
  have _ : Nonempty { Γ : LabeledReducedGraph τ.n // Γ.combType = τ ∧ Γ.IsCyclicallyReduced } :=
    Fintype.card_pos_iff.mp (by
      rw [← LCountCR_def, LCountCR_eq]; exact Nat.mul_pos (sCount_pos_n_pos hs) hs)
  rw [randomSubgroupCRCombPMF, randomLabeledCRCombPMF_eq_uniform τ hs]
  exact uniformFintype_map_subgroupOfLabeled
    (P := fun Γ : LabeledReducedGraph τ.n ↦ Γ.combType = τ ∧ Γ.IsCyclicallyReduced)
    (Q := fun H : Subgroup PSL(2, ℤ) ↦
      IsStallingsCombType H τ ∧ (stallingsGraph H).IsCyclicallyReduced)
    (fun Γ ↦ and_congr
      ((combType_iff_hasCombType Γ).trans (hasCombType_iff_isStallingsCombType _ _))
      (subgroupOfLabeled_isCR_iff' Γ).symm)
    (fun _ h ↦ hasSize_of_hasCombType ((hasCombType_iff_isStallingsCombType _ _).mpr h.1))
    inferInstance

/-! ### 4. Random Generation for a Given Size and Isomorphism Type (Section 5.3) -/

/-- The set of size-`n` subgroups of `PSL(2, ℤ)` of isomorphism type `σ` is finite. -/
theorem finite_hasSize_hasIsomType (n : ℕ) (σ : IsomType) :
    Finite { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } :=
  finite_of_hasSize_pred
    (P := fun Γ : LabeledReducedGraph n ↦ HasIsomType (subgroupOfLabeled Γ) σ)
    (fun Γ ↦ ⟨fun h ↦ ⟨hasSize_subgroupOfLabeled Γ, h⟩, And.right⟩) (fun _ h ↦ h.1)

/-- The set of size-`n` `PSL(2, ℤ)`-cyclically reduced subgroups of isomorphism type `σ` is
finite. -/
theorem finite_hasSize_hasIsomType_cr (n : ℕ) (σ : IsomType) :
    Finite { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
  finite_of_hasSize_pred
    (P := fun Γ : LabeledReducedGraph n ↦
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced)
    (fun Γ ↦ ⟨fun ⟨hσ, hcr⟩ ↦ ⟨hasSize_subgroupOfLabeled Γ, hσ,
        (subgroupOfLabeled_isCR_iff' Γ).mpr hcr⟩,
      fun ⟨_, hσ, hcr⟩ ↦ ⟨hσ, (subgroupOfLabeled_isCR_iff' Γ).mp hcr⟩⟩) (fun _ h ↦ h.1)

private noncomputable def isomCREquivLocal (n : ℕ) (σ : IsomType) :
    (Σ _ : Subtype (fun _ : LabeledCRGraph (combTypeIsomCR n σ) ↦ ValidIsomCR n σ),
        Finset.Icc 1 n) ≃
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } where
  toFun p := ⟨p.1.1.toLabeledReduced p.2,
    (hasIsomType_and_cr_iff σ _).mpr ⟨p.1.2, p.1.1.toLabeledReduced_combType p.2,
      p.1.1.toLabeledReduced_rootHasA p.2, p.1.1.toLabeledReduced_rootHasB p.2⟩⟩
  invFun Γ :=
    have h := (hasIsomType_and_cr_iff σ Γ.1).mp Γ.2
    let p := labeledReducedEquivCR (combTypeIsomCR n σ) ⟨Γ.1, h.2⟩
    ⟨⟨p.1, h.1⟩, p.2⟩
  left_inv := fun ⟨⟨Δ, _⟩, r⟩ ↦ by
    dsimp only
    have heq : (⟨Δ.toLabeledReduced r, Δ.toLabeledReduced_combType r,
        Δ.toLabeledReduced_rootHasA r, Δ.toLabeledReduced_rootHasB r⟩ :
        { Γ : LabeledReducedGraph (combTypeIsomCR n σ).n //
          Γ.combType = combTypeIsomCR n σ ∧ Γ.rootHasA ∧ Γ.rootHasB }) =
        (labeledReducedEquivCR (combTypeIsomCR n σ)).symm (Δ, r) :=
      Subtype.ext (labeledReducedEquivCR_symm_apply (Δ, r)).symm
    have h := congr_arg (labeledReducedEquivCR (combTypeIsomCR n σ)) heq
    rw [Equiv.apply_symm_apply] at h; rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Sigma.ext (Subtype.ext h1) (heq_of_eq h2)
  right_inv Γ := Subtype.ext <| by
    have h := (hasIsomType_and_cr_iff σ Γ.1).mp Γ.2
    have hinv := congr_arg Subtype.val
      ((labeledReducedEquivCR (combTypeIsomCR n σ)).symm_apply_apply ⟨Γ.1, h.2⟩)
    rwa [labeledReducedEquivCR_symm_apply] at hinv

private noncomputable def isomHasAEquivLocal (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    (Σ a : Subtype (fun _ : LabeledCRGraph (combTypeIsomHasA_cr n σ) ↦ ValidIsomHasA n σ),
        a.1.bLoops) ≃
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } where
  toFun p :=
    ⟨LabeledCRGraph.deleteBLoop (τ := combTypeIsomHasA n σ) p.1.1 p.2.1 p.2.2,
      (hasIsomType_and_hasA_not_hasB_iff hn σ _).mpr
        ⟨p.1.2, LabeledCRGraph.deleteBLoop_combType (τ := combTypeIsomHasA n σ) p.1.1 p.2.1 p.2.2,
          LabeledCRGraph.deleteBLoop_rootHasA (τ := combTypeIsomHasA n σ) p.1.1 p.2.1 p.2.2,
          LabeledCRGraph.deleteBLoop_not_rootHasB (τ := combTypeIsomHasA n σ) p.1.1 p.2.1 p.2.2⟩⟩
  invFun Γ :=
    have h := (hasIsomType_and_hasA_not_hasB_iff hn σ Γ.1).mp Γ.2
    let p := labeledReducedEquivAddBLoop (combTypeIsomHasA n σ) ⟨Γ.1, h.2⟩
    ⟨⟨p.1, h.1⟩, p.2⟩
  left_inv := fun ⟨⟨Δ, _⟩, r⟩ ↦ by
    dsimp only
    have heq : (⟨LabeledCRGraph.deleteBLoop (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteBLoop_combType (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteBLoop_rootHasA (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteBLoop_not_rootHasB (τ := combTypeIsomHasA n σ) Δ r.1 r.2⟩ :
        { Γ : LabeledReducedGraph (combTypeIsomHasA n σ).n //
          Γ.combType = combTypeIsomHasA n σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB }) =
        (labeledReducedEquivAddBLoop (combTypeIsomHasA n σ)).symm ⟨Δ, r⟩ :=
      Subtype.ext (labeledReducedEquivAddBLoop_symm_apply (τ := combTypeIsomHasA n σ) ⟨Δ, r⟩).symm
    have h := congr_arg (labeledReducedEquivAddBLoop (combTypeIsomHasA n σ)) heq
    rw [Equiv.apply_symm_apply] at h; rcases Sigma.ext_iff.mp h with ⟨h1, h2⟩
    exact Sigma.ext (Subtype.ext h1) h2
  right_inv Γ := Subtype.ext <| by
    have h := (hasIsomType_and_hasA_not_hasB_iff hn σ Γ.1).mp Γ.2
    have hinv := congr_arg Subtype.val
      ((labeledReducedEquivAddBLoop (combTypeIsomHasA n σ)).symm_apply_apply ⟨Γ.1, h.2⟩)
    rwa [labeledReducedEquivAddBLoop_symm_apply] at hinv

private noncomputable def isomHasBEquivLocal (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    (Σ a : Subtype (fun _ : LabeledCRGraph (combTypeIsomHasB_cr n σ) ↦ ValidIsomHasB n σ),
        a.1.aLoops) ≃
      { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB } where
  toFun p :=
    ⟨LabeledCRGraph.deleteALoop (τ := combTypeIsomHasB n σ) p.1.1 p.2.1 p.2.2,
      (hasIsomType_and_not_hasA_hasB_iff hn σ _).mpr
        ⟨p.1.2, LabeledCRGraph.deleteALoop_combType (τ := combTypeIsomHasB n σ) p.1.1 p.2.1 p.2.2,
          LabeledCRGraph.deleteALoop_not_rootHasA (τ := combTypeIsomHasB n σ) p.1.1 p.2.1 p.2.2,
          LabeledCRGraph.deleteALoop_rootHasB (τ := combTypeIsomHasB n σ) p.1.1 p.2.1 p.2.2⟩⟩
  invFun Γ :=
    have h := (hasIsomType_and_not_hasA_hasB_iff hn σ Γ.1).mp Γ.2
    let p := labeledReducedEquivAddALoop (combTypeIsomHasB n σ) ⟨Γ.1, h.2⟩
    ⟨⟨p.1, h.1⟩, p.2⟩
  left_inv := fun ⟨⟨Δ, _⟩, r⟩ ↦ by
    dsimp only
    have heq : (⟨LabeledCRGraph.deleteALoop (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteALoop_combType (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteALoop_not_rootHasA (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
        LabeledCRGraph.deleteALoop_rootHasB (τ := combTypeIsomHasB n σ) Δ r.1 r.2⟩ :
        { Γ : LabeledReducedGraph (combTypeIsomHasB n σ).n //
          Γ.combType = combTypeIsomHasB n σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB }) =
        (labeledReducedEquivAddALoop (combTypeIsomHasB n σ)).symm ⟨Δ, r⟩ :=
      Subtype.ext (labeledReducedEquivAddALoop_symm_apply (τ := combTypeIsomHasB n σ) ⟨Δ, r⟩).symm
    have h := congr_arg (labeledReducedEquivAddALoop (combTypeIsomHasB n σ)) heq
    rw [Equiv.apply_symm_apply] at h; rcases Sigma.ext_iff.mp h with ⟨h1, h2⟩
    exact Sigma.ext (Subtype.ext h1) h2
  right_inv Γ := Subtype.ext <| by
    have h := (hasIsomType_and_not_hasA_hasB_iff hn σ Γ.1).mp Γ.2
    have hinv := congr_arg Subtype.val
      ((labeledReducedEquivAddALoop (combTypeIsomHasB n σ)).symm_apply_apply ⟨Γ.1, h.2⟩)
    rwa [labeledReducedEquivAddALoop_symm_apply] at hinv

private noncomputable def isomDecompEquivLocal (n : ℕ) (σ : IsomType) (hn : 2 ≤ n) :
    ((Σ _ : Subtype (fun _ : LabeledCRGraph (combTypeIsomCR n σ) ↦ ValidIsomCR n σ),
        Finset.Icc 1 n) ⊕
     (Σ a : Subtype (fun _ : LabeledCRGraph (combTypeIsomHasA_cr n σ) ↦ ValidIsomHasA n σ),
        a.1.bLoops) ⊕
     (Σ a : Subtype (fun _ : LabeledCRGraph (combTypeIsomHasB_cr n σ) ↦ ValidIsomHasB n σ),
        a.1.aLoops)) ≃
      { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
  let eSum :
      ({ Γ : LabeledReducedGraph n //
          HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } ⊕
       { Γ : LabeledReducedGraph n //
          HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.rootHasA ∧ ¬ Γ.rootHasB } ⊕
       { Γ : LabeledReducedGraph n //
          HasIsomType (subgroupOfLabeled Γ) σ ∧ ¬ Γ.rootHasA ∧ Γ.rootHasB }) ≃
      { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
    { toFun
        | .inl Γ => ⟨Γ.1, Γ.2.1⟩
        | .inr (.inl Γ) => ⟨Γ.1, Γ.2.1⟩
        | .inr (.inr Γ) => ⟨Γ.1, Γ.2.1⟩
      invFun Γ :=
        if ha : Γ.1.rootHasA then
          if hb : Γ.1.rootHasB then
            .inl ⟨Γ.1, Γ.2, (LabeledReducedGraph.isCyclicallyReduced_iff _).mpr ⟨ha, hb⟩⟩
          else .inr (.inl ⟨Γ.1, Γ.2, ha, hb⟩)
        else .inr (.inr ⟨Γ.1, Γ.2, ha, (Γ.1.rootHasA_or_rootHasB hn).resolve_left ha⟩)
      left_inv
        | .inl Γ => by
          have hAB := (LabeledReducedGraph.isCyclicallyReduced_iff Γ.1).mp Γ.2.2
          simp only [hAB.1, hAB.2, ↓reduceDIte]
        | .inr (.inl Γ) => by simp only [Γ.2.2.1, Γ.2.2.2, ↓reduceDIte]
        | .inr (.inr Γ) => by simp only [Γ.2.2.1, ↓reduceDIte]
      right_inv Γ := by dsimp only; split_ifs <;> rfl }
  ((isomCREquivLocal n σ).sumCongr
    ((isomHasAEquivLocal n σ hn).sumCongr (isomHasBEquivLocal n σ hn))).trans eSum

private lemma card_subtype_const_prop {α : Type*} [Fintype α] (P : Prop) [Decidable P] :
    Fintype.card (Subtype (fun _ : α ↦ P)) = if P then Fintype.card α else 0 := by
  split_ifs with hP
  · exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ hP)
  · rw [Fintype.card_eq_zero_iff]; exact ⟨fun x ↦ hP x.2⟩

private lemma pos_of_lt_ite_mul {k m s : ℕ} {P : Prop} [Decidable P]
    (h : k < if P then m * s else 0) : P ∧ 0 < s ∧ k < m * s := by
  split_ifs at h with hP
  · refine ⟨hP, ?_, h⟩; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega
  · omega

private lemma rcrgPMF_map_eq_subtype_const {τ : CombType} {P : Prop} [Decidable P] {γ : Type*}
    (hA : 0 < Fintype.card (Subtype (fun _ : LabeledCRGraph τ ↦ P)))
    (hs : 0 < sCount τ) (f : LabeledCRGraph τ → γ) (g : Subtype (fun _ : LabeledCRGraph τ ↦ P) → γ)
    (hfg : ∀ a, f a.1 = g a) :
    let _ : Nonempty (Subtype (fun _ : LabeledCRGraph τ ↦ P)) := Fintype.card_pos_iff.mp hA
    (rcrgPMF τ hs).map f = (PMF.uniformFintype (Subtype (fun _ : LabeledCRGraph τ ↦ P))).map g := by
  have _ : Nonempty (Subtype (fun _ : LabeledCRGraph τ ↦ P)) := Fintype.card_pos_iff.mp hA
  have hP : P := (Classical.arbitrary (Subtype (fun _ : LabeledCRGraph τ ↦ P))).2
  have _ : Nonempty (LabeledCRGraph τ) := Fintype.card_pos_iff.mp (sCount_def τ ▸ hs)
  rw [rcrgPMF_eq_uniform τ hs,
    ← uniformFintype_map_equiv (Equiv.subtypeUnivEquiv (α := LabeledCRGraph τ) (fun _ ↦ hP)),
    PMF.map_comp]
  congr 1; funext a; exact hfg a

/-- Uniform random generator for size-`n` (`2 ≤ n`) labeled `PSL(2, ℤ)`-reduced graphs of
isomorphism type `σ` (`0 < LCountIsom n σ`), implementing Steps (1)–(4) of Section 5.3 with the
repaired Proposition 4.3 Case-3 parameters (`combTypeIsomHasB_cr`). -/
noncomputable def randomLabeledReducedIsomPMF (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsom n σ) :
    PMF { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
  let _ : Nonempty (Fin (LCountIsom n σ)) := ⟨⟨0, hL⟩⟩
  let w₁ := LCountIsomCR n σ
  let w₂ := LCountIsomNotCRHasA n σ
  (PMF.uniformFintype (Fin (LCountIsom n σ))).bind fun p ↦
    if hp₁ : p.1 < w₁ then
      have h1 := pos_of_lt_ite_mul (by simpa only [w₁, LCountIsomCR_eq] using hp₁)
      have hq : p.1 / sCount (combTypeIsomCR n σ) < n :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1.2.2)
      (rcrgPMF (combTypeIsomCR n σ) h1.2.1).map fun Δ ↦
        ⟨Δ.toLabeledReduced ⟨p.1 / sCount (combTypeIsomCR n σ) + 1,
            Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq⟩⟩,
          ((hasIsomType_and_cr_iff σ _).mpr ⟨h1.1, Δ.toLabeledReduced_combType _,
            Δ.toLabeledReduced_rootHasA _, Δ.toLabeledReduced_rootHasB _⟩).1⟩
    else if hp₂ : p.1 < w₁ + w₂ then
      have h2 := pos_of_lt_ite_mul (show p.1 - w₁ <
          if ValidIsomHasA n σ then (σ.l₃ + 1) * sCount (combTypeIsomHasA_cr n σ) else 0 by
        have hw2 : w₂ =
            if ValidIsomHasA n σ then (σ.l₃ + 1) * sCount (combTypeIsomHasA_cr n σ) else 0 :=
          LCountIsomNotCRHasA_eq n σ hn
        omega)
      have hq : (p.1 - w₁) / sCount (combTypeIsomHasA_cr n σ) < σ.l₃ + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2.2.2)
      (rcrgPMF (combTypeIsomHasA_cr n σ) h2.2.1).map fun Δ ↦
        let r := Δ.bLoops.orderIsoOfFin Δ.card_bLoops
          ⟨(p.1 - w₁) / sCount (combTypeIsomHasA_cr n σ), hq⟩
        ⟨LabeledCRGraph.deleteBLoop (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
          ((hasIsomType_and_hasA_not_hasB_iff hn σ _).mpr
            ⟨h2.1, LabeledCRGraph.deleteBLoop_combType (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
              LabeledCRGraph.deleteBLoop_rootHasA (τ := combTypeIsomHasA n σ) Δ r.1 r.2,
              LabeledCRGraph.deleteBLoop_not_rootHasB (τ := combTypeIsomHasA n σ) Δ r.1 r.2⟩).1⟩
    else
      have h3 := pos_of_lt_ite_mul (show p.1 - (w₁ + w₂) <
          if ValidIsomHasB n σ then (σ.l₂ + 1) * sCount (combTypeIsomHasB_cr n σ) else 0 by
        have hsum := LCountIsom_eq_sum n σ hn
        have hw3 : LCountIsomNotCRHasB n σ =
            if ValidIsomHasB n σ then (σ.l₂ + 1) * sCount (combTypeIsomHasB_cr n σ) else 0 :=
          LCountIsomNotCRHasB_eq n σ hn
        have := p.2; omega)
      have hq : (p.1 - (w₁ + w₂)) / sCount (combTypeIsomHasB_cr n σ) < σ.l₂ + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h3.2.2)
      (rcrgPMF (combTypeIsomHasB_cr n σ) h3.2.1).map fun Δ ↦
        let r := Δ.aLoops.orderIsoOfFin Δ.card_aLoops
          ⟨(p.1 - (w₁ + w₂)) / sCount (combTypeIsomHasB_cr n σ), hq⟩
        ⟨LabeledCRGraph.deleteALoop (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
          ((hasIsomType_and_not_hasA_hasB_iff hn σ _).mpr
            ⟨h3.1, LabeledCRGraph.deleteALoop_combType (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
              LabeledCRGraph.deleteALoop_not_rootHasA (τ := combTypeIsomHasB n σ) Δ r.1 r.2,
              LabeledCRGraph.deleteALoop_rootHasB (τ := combTypeIsomHasB n σ) Δ r.1 r.2⟩).1⟩

/-- Correctness of `randomLabeledReducedIsomPMF`: it produces the exact uniform distribution on
size-`n` labeled `PSL(2, ℤ)`-reduced graphs of isomorphism type `σ`. -/
theorem randomLabeledReducedIsomPMF_eq_uniform (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsom n σ)
    [Fintype { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ }] :
    let _ : Nonempty { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
      Fintype.card_pos_iff.mp (LCountIsom_def n σ ▸ hL)
    randomLabeledReducedIsomPMF n hn σ hL =
      PMF.uniformFintype { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } := by
  have _ : Nonempty { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
    Fintype.card_pos_iff.mp (LCountIsom_def n σ ▸ hL)
  let A₁ := Subtype (fun _ : LabeledCRGraph (combTypeIsomCR n σ) ↦ ValidIsomCR n σ)
  let A₂ := Subtype (fun _ : LabeledCRGraph (combTypeIsomHasA_cr n σ) ↦ ValidIsomHasA n σ)
  let A₃ := Subtype (fun _ : LabeledCRGraph (combTypeIsomHasB_cr n σ) ↦ ValidIsomHasB n σ)
  have hw₁ : LCountIsomCR n σ = n * Fintype.card A₁ := by
    rw [LCountIsomCR_eq, card_subtype_const_prop, sCount_def]; split_ifs <;> simp
  have hw₂ : LCountIsomNotCRHasA n σ = (σ.l₃ + 1) * Fintype.card A₂ := by
    rw [LCountIsomNotCRHasA_eq n σ hn, card_subtype_const_prop, ← combTypeIsomHasA_cr_def,
      sCount_def]; split_ifs <;> simp
  have hw₃ : LCountIsomNotCRHasB n σ = (σ.l₂ + 1) * Fintype.card A₃ := by
    rw [LCountIsomNotCRHasB_eq n σ hn, card_subtype_const_prop, ← combTypeIsomHasB_cr_def,
      sCount_def]; split_ifs <;> simp
  have hN : LCountIsom n σ =
      n * Fintype.card A₁ + (σ.l₃ + 1) * Fintype.card A₂ + (σ.l₂ + 1) * Fintype.card A₃ := by
    rw [LCountIsom_eq_sum n σ hn, hw₁, hw₂, hw₃]
  dsimp only [randomLabeledReducedIsomPMF]
  refine uniformFintype_three_blocks hN hL (fun _ ↦ finEquivIcc n)
    (fun a ↦ (a.1.bLoops.orderIsoOfFin a.1.card_bLoops).toEquiv)
    (fun a ↦ (a.1.aLoops.orderIsoOfFin a.1.card_aLoops).toEquiv)
    (isomDecompEquivLocal n σ hn) _ (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp₁ : p.1 < LCountIsomCR n σ := hw₁.symm ▸ hp
    have hA : 0 < Fintype.card A₁ := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp; omega
    have hval : ValidIsomCR n σ := (Fintype.card_pos_iff.mp hA).some.2
    have hcard : Fintype.card A₁ = sCount (combTypeIsomCR n σ) := by
      rw [card_subtype_const_prop, ite_eq_left_iff.mpr (absurd hval), sCount_def]
    dsimp only; split_ifs
    refine rcrgPMF_map_eq_subtype_const hA (hcard ▸ hA) _ _ fun a ↦ Subtype.ext ?_
    simp only [isomDecompEquivLocal, isomCREquivLocal, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.coe_fn_mk, finEquivIcc, hcard]; rfl
  · have hnp₁ : ¬ p.1 < LCountIsomCR n σ := by rw [hw₁]; omega
    have hp₂ : p.1 < LCountIsomCR n σ + LCountIsomNotCRHasA n σ := by rw [hw₁, hw₂]; exact hp.2
    have hA : 0 < Fintype.card A₂ := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hp; omega
    have hval : ValidIsomHasA n σ := (Fintype.card_pos_iff.mp hA).some.2
    have hcard : Fintype.card A₂ = sCount (combTypeIsomHasA_cr n σ) := by
      rw [card_subtype_const_prop, ite_eq_left_iff.mpr (absurd hval), sCount_def]
    dsimp only; split_ifs
    refine rcrgPMF_map_eq_subtype_const hA (hcard ▸ hA) _ _ fun a ↦ Subtype.ext ?_
    simp only [isomDecompEquivLocal, isomHasAEquivLocal, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Sum.map_inl, Equiv.coe_fn_mk, hcard, hw₁]; rfl
  · have hnp₁ : ¬ p.1 < LCountIsomCR n σ := by rw [hw₁]; omega
    have hnp₂ : ¬ p.1 < LCountIsomCR n σ + LCountIsomNotCRHasA n σ := by rw [hw₁, hw₂]; omega
    have hA : 0 < Fintype.card A₃ := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hN; have := p.2; omega
    have hval : ValidIsomHasB n σ := (Fintype.card_pos_iff.mp hA).some.2
    have hcard : Fintype.card A₃ = sCount (combTypeIsomHasB_cr n σ) := by
      rw [card_subtype_const_prop, ite_eq_left_iff.mpr (absurd hval), sCount_def]
    dsimp only; split_ifs
    refine rcrgPMF_map_eq_subtype_const hA (hcard ▸ hA) _ _ fun a ↦ Subtype.ext ?_
    simp only [isomDecompEquivLocal, isomHasBEquivLocal, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.coe_fn_mk, hcard, hw₁, hw₂]; rfl

/-- Uniform random generator for size-`n` (`2 ≤ n`) subgroups of `PSL(2, ℤ)` of isomorphism type
`σ` (`0 < LCountIsom n σ`), obtained by drawing a labeled reduced graph and forgetting its vertex
labeling (Section 5.3). -/
noncomputable def randomSubgroupIsomPMF (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsom n σ) :
    PMF { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } :=
  (randomLabeledReducedIsomPMF n hn σ hL).map fun Γ ↦
    ⟨subgroupOfLabeled Γ.1, hasSize_subgroupOfLabeled Γ.1, Γ.2⟩

/-- Correctness of `randomSubgroupIsomPMF`: forgetting vertex labels produces the exact uniform
distribution on size-`n` subgroups of `PSL(2, ℤ)` of isomorphism type `σ`. -/
theorem randomSubgroupIsomPMF_eq_uniform (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsom n σ)
    [Fintype { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ }] :
    let _ : Nonempty { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } :=
      (Nat.card_pos_iff.mp (by
        rw [← HCountIsom_def]; have h := LCountIsom_eq_factorial_mul_HCountIsom n σ hn
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega)).1
    randomSubgroupIsomPMF n hn σ hL =
      PMF.uniformFintype { H : Subgroup PSL(2, ℤ) // HasSize H n ∧ HasIsomType H σ } := by
  classical
  have _ : Nonempty { Γ : LabeledReducedGraph n // HasIsomType (subgroupOfLabeled Γ) σ } :=
    Fintype.card_pos_iff.mp (LCountIsom_def n σ ▸ hL)
  rw [randomSubgroupIsomPMF, randomLabeledReducedIsomPMF_eq_uniform n hn σ hL]
  exact uniformFintype_map_subgroupOfLabeled
    (P := fun Γ : LabeledReducedGraph n ↦ HasIsomType (subgroupOfLabeled Γ) σ)
    (Q := fun H : Subgroup PSL(2, ℤ) ↦ HasSize H n ∧ HasIsomType H σ)
    (fun Γ ↦ ⟨fun h ↦ ⟨hasSize_subgroupOfLabeled Γ, h⟩, And.right⟩)
    (fun _ h ↦ h.1) inferInstance

/-- Uniform random generator for size-`n` (`2 ≤ n`) labeled `PSL(2, ℤ)`-cyclically reduced graphs
of isomorphism type `σ` (`0 < LCountIsomCR n σ`), implementing the cyclically reduced variant of
Section 5.3. -/
noncomputable def randomLabeledCRIsomPMF (n : ℕ) (_hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsomCR n σ) :
    PMF { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } :=
  have h1 := pos_of_lt_ite_mul (by rwa [← LCountIsomCR_eq])
  have heq : LCountIsomCR n σ = n * sCount (combTypeIsomCR n σ) := by
    rw [LCountIsomCR_eq, ite_eq_left_iff.mpr (absurd h1.1)]
  let _ : Nonempty (Fin (LCountIsomCR n σ)) := ⟨⟨0, hL⟩⟩
  (PMF.uniformFintype (Fin (LCountIsomCR n σ))).bind fun p ↦
    have hq : p.1 / sCount (combTypeIsomCR n σ) < n :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← heq]; exact p.2)
    (rcrgPMF (combTypeIsomCR n σ) h1.2.1).map fun Δ ↦
      ⟨Δ.toLabeledReduced ⟨p.1 / sCount (combTypeIsomCR n σ) + 1,
          Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq⟩⟩,
        (hasIsomType_and_cr_iff σ _).mpr ⟨h1.1, Δ.toLabeledReduced_combType _,
          Δ.toLabeledReduced_rootHasA _, Δ.toLabeledReduced_rootHasB _⟩⟩

/-- Correctness of `randomLabeledCRIsomPMF`. -/
theorem randomLabeledCRIsomPMF_eq_uniform (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsomCR n σ)
    [Fintype { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced }] :
    let _ : Nonempty { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } :=
      Fintype.card_pos_iff.mp (LCountIsomCR_def n σ ▸ hL)
    randomLabeledCRIsomPMF n hn σ hL =
      PMF.uniformFintype { Γ : LabeledReducedGraph n //
        HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } := by
  have _ : Nonempty { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } :=
    Fintype.card_pos_iff.mp (LCountIsomCR_def n σ ▸ hL)
  let A₁ := Subtype (fun _ : LabeledCRGraph (combTypeIsomCR n σ) ↦ ValidIsomCR n σ)
  have hN : LCountIsomCR n σ = n * Fintype.card A₁ := by
    rw [LCountIsomCR_eq, card_subtype_const_prop, sCount_def]; split_ifs <;> simp
  dsimp only [randomLabeledCRIsomPMF]
  refine uniformFintype_single_block hN hL (fun _ ↦ finEquivIcc n) (isomCREquivLocal n σ) _
    fun p ↦ ?_
  have hA : 0 < Fintype.card A₁ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hN; omega
  have hval : ValidIsomCR n σ := (Fintype.card_pos_iff.mp hA).some.2
  have hcard : Fintype.card A₁ = sCount (combTypeIsomCR n σ) := by
    rw [card_subtype_const_prop, ite_eq_left_iff.mpr (absurd hval), sCount_def]
  refine rcrgPMF_map_eq_subtype_const hA (hcard ▸ hA) _ _ fun a ↦ Subtype.ext ?_
  simp only [isomCREquivLocal, Equiv.coe_fn_mk, finEquivIcc, hcard]; rfl

/-- Uniform random generator for size-`n` (`2 ≤ n`) `PSL(2, ℤ)`-cyclically reduced subgroups of
isomorphism type `σ` (`0 < LCountIsomCR n σ`), implementing the cyclically reduced variant of
Section 5.3. -/
noncomputable def randomSubgroupCRIsomPMF (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsomCR n σ) :
    PMF { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
  (randomLabeledCRIsomPMF n hn σ hL).map fun Γ ↦
    ⟨subgroupOfLabeled Γ.1, hasSize_subgroupOfLabeled Γ.1, Γ.2.1,
      (subgroupOfLabeled_isCR_iff' Γ.1).mpr Γ.2.2⟩

/-- Correctness of `randomSubgroupCRIsomPMF`. -/
theorem randomSubgroupCRIsomPMF_eq_uniform (n : ℕ) (hn : 2 ≤ n) (σ : IsomType)
    (hL : 0 < LCountIsomCR n σ)
    [Fintype { H : Subgroup PSL(2, ℤ) //
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced }] :
    let _ : Nonempty { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } :=
      (Nat.card_pos_iff.mp (by
        rw [← HCountIsomCR_def]; have h := LCountIsomCR_eq_factorial_mul_HCountIsomCR n σ
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega)).1
    randomSubgroupCRIsomPMF n hn σ hL =
      PMF.uniformFintype { H : Subgroup PSL(2, ℤ) //
        HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced } := by
  classical
  have _ : Nonempty { Γ : LabeledReducedGraph n //
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced } :=
    Fintype.card_pos_iff.mp (LCountIsomCR_def n σ ▸ hL)
  rw [randomSubgroupCRIsomPMF, randomLabeledCRIsomPMF_eq_uniform n hn σ hL]
  exact uniformFintype_map_subgroupOfLabeled
    (P := fun Γ : LabeledReducedGraph n ↦
      HasIsomType (subgroupOfLabeled Γ) σ ∧ Γ.IsCyclicallyReduced)
    (Q := fun H : Subgroup PSL(2, ℤ) ↦
      HasSize H n ∧ HasIsomType H σ ∧ (stallingsGraph H).IsCyclicallyReduced)
    (fun Γ ↦ ⟨fun ⟨hσ, hcr⟩ ↦ ⟨hasSize_subgroupOfLabeled Γ, hσ,
        (subgroupOfLabeled_isCR_iff' Γ).mpr hcr⟩,
      fun ⟨_, hσ, hcr⟩ ↦ ⟨hσ, (subgroupOfLabeled_isCR_iff' Γ).mp hcr⟩⟩)
    (fun _ h ↦ h.1) inferInstance

end

end Papers.arxiv_2310_18923
