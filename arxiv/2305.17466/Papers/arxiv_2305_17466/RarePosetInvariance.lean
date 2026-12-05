module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17466.PrecedenceHelpers

/-!
# Rare-Letter Poset Invariance and Quartic-Quadratic Word Combination

This module provides algebraic combination lemmas in the $\Sigma$-calculus and establishes that
when $B_0$ satisfies an identity $\mathbf{p} \approx \mathbf{q}$, the rare-letter poset
$(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain if and only if
$(R(\mathbf{q}), \xrightarrow{\mathbf{q}}|_{R(\mathbf{q})})$ is a chain, and that
$\xrightarrow{\mathbf{p}}$ and $\xrightarrow{\mathbf{q}}$ agree on rare letters
(Lemma 6(3), Case 1, `\label{isomorphism}`).

## Main declarations

- `sigmaLe_combine_x2Q_y2Q_into_x4y2Q`, `sigmaLe_combine_Px2_Py2_into_Px4y2`,
  `sigmaLe_combine_Px2Q_Py2Q_into_Px4y2Q`: deriving $x^4 y^2$ factors from $x^2 + y^2$ in
  $\Sigma$-calculus.
- `isChain_rarePoset_of_satisfies_brandtB0`: invariance of the chain property of `RarePoset`.
- `precedes_rare_of_satisfies_brandtB0`: invariance of $\xrightarrow{\mathbf{p}}$ restricted to
  rare letters (Lemma 6(3), Case 1).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section RarePosetInvariance

variable {α : Type u}

/-- Combining $\mathbf{q} \le_{\Sigma} x^2 Q$ and $\mathbf{q} \le_{\Sigma} y^2 Q$ yields
$\mathbf{q} \le_{\Sigma} x^4 y^2 Q$. -/
theorem sigmaLe_combine_x2Q_y2Q_into_x4y2Q
    {q : addIdempSemiring.Term α} (Q : FreeSemigroup α) (x y : α)
    (hx : SigmaLe q ((FreeSemigroup.of x * FreeSemigroup.of x) * Q).toTerm)
    (hy : SigmaLe q ((FreeSemigroup.of y * FreeSemigroup.of y) * Q).toTerm) :
    SigmaLe q (((FreeSemigroup.of x * FreeSemigroup.of x) *
      (FreeSemigroup.of x * FreeSemigroup.of x)) *
      ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm := by
  classical
  have hsum := sigmaLe_add_of_sigmaLe hx hy
  have hd1 : SigmaEq
      (addTerm ((FreeSemigroup.of x * FreeSemigroup.of x) * Q).toTerm
        ((FreeSemigroup.of y * FreeSemigroup.of y) * Q).toTerm)
      (mulTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)) Q.toTerm) :=
    sigmaEq_trans (sigmaEq_add (sigmaEq_toTerm_mul _ _) (sigmaEq_toTerm_mul _ _))
      (sigmaEq_right_distrib (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1) Q.toTerm).symm
  have hd2 : SigmaEq
      (mulTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)) Q.toTerm)
      (((FreeSemigroup.of x * FreeSemigroup.of x) *
        (FreeSemigroup.of x * FreeSemigroup.of x)) *
        ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm := by
    have hsq := sigmaEq_squareSummand (powSuccTerm (.var x) 1) (.var y)
    have hmul_b : SigmaEq
        (mulTerm (mulTerm (powSuccTerm (powSuccTerm (.var x) 1) 1) (powSuccTerm (.var y) 1))
          Q.toTerm)
        (((FreeSemigroup.of x * FreeSemigroup.of x) *
          (FreeSemigroup.of x * FreeSemigroup.of x)) *
          ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm :=
      sigmaEq_of_wordSupport_eq (by
        ext w
        simp [Term.wordSupport_mulTerm, mem_mulFinset, mul_assoc]
        tauto)
    exact sigmaEq_trans (sigmaEq_mul hsq (sigmaEq_refl _)) hmul_b
  exact sigmaLe_congr (sigmaEq_refl q) (sigmaEq_trans hd1 hd2) hsum

/-- Combining $\mathbf{q} \le_{\Sigma} P x^2$ and $\mathbf{q} \le_{\Sigma} P y^2$ yields
$\mathbf{q} \le_{\Sigma} P x^4 y^2$. -/
theorem sigmaLe_combine_Px2_Py2_into_Px4y2
    {q : addIdempSemiring.Term α} (P : FreeSemigroup α) (x y : α)
    (hx : SigmaLe q (P * (FreeSemigroup.of x * FreeSemigroup.of x)).toTerm)
    (hy : SigmaLe q (P * (FreeSemigroup.of y * FreeSemigroup.of y)).toTerm) :
    SigmaLe q (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
      (FreeSemigroup.of x * FreeSemigroup.of x)) *
      (FreeSemigroup.of y * FreeSemigroup.of y))).toTerm := by
  classical
  have hsum := sigmaLe_add_of_sigmaLe hx hy
  have hd1 : SigmaEq
      (addTerm (P * (FreeSemigroup.of x * FreeSemigroup.of x)).toTerm
        (P * (FreeSemigroup.of y * FreeSemigroup.of y)).toTerm)
      (mulTerm P.toTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1))) :=
    sigmaEq_trans (sigmaEq_add (sigmaEq_toTerm_mul _ _) (sigmaEq_toTerm_mul _ _))
      (sigmaEq_left_distrib P.toTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)).symm
  have hd2 : SigmaEq
      (mulTerm P.toTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)))
      (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
        (FreeSemigroup.of x * FreeSemigroup.of x)) *
        (FreeSemigroup.of y * FreeSemigroup.of y))).toTerm := by
    have hsq := sigmaEq_squareSummand (powSuccTerm (.var x) 1) (.var y)
    have hmul_b : SigmaEq
        (mulTerm P.toTerm
          (mulTerm (powSuccTerm (powSuccTerm (.var x) 1) 1) (powSuccTerm (.var y) 1)))
        (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
          (FreeSemigroup.of x * FreeSemigroup.of x)) *
          (FreeSemigroup.of y * FreeSemigroup.of y))).toTerm :=
      sigmaEq_of_wordSupport_eq (by
        ext w
        simp [Term.wordSupport_mulTerm, mem_mulFinset, mul_assoc]
        tauto)
    exact sigmaEq_trans (sigmaEq_mul (sigmaEq_refl _) hsq) hmul_b
  exact sigmaLe_congr (sigmaEq_refl q) (sigmaEq_trans hd1 hd2) hsum

/-- Combining $\mathbf{q} \le_{\Sigma} P x^2 Q$ and $\mathbf{q} \le_{\Sigma} P y^2 Q$ yields
$\mathbf{q} \le_{\Sigma} P x^4 y^2 Q$. -/
theorem sigmaLe_combine_Px2Q_Py2Q_into_Px4y2Q
    {q : addIdempSemiring.Term α} (P Q : FreeSemigroup α) (x y : α)
    (hx : SigmaLe q (P * ((FreeSemigroup.of x * FreeSemigroup.of x) * Q)).toTerm)
    (hy : SigmaLe q (P * ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm) :
    SigmaLe q (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
      (FreeSemigroup.of x * FreeSemigroup.of x)) *
      ((FreeSemigroup.of y * FreeSemigroup.of y) * Q))).toTerm := by
  classical
  have hsum := sigmaLe_add_of_sigmaLe hx hy
  have hd1 : SigmaEq
      (addTerm (P * ((FreeSemigroup.of x * FreeSemigroup.of x) * Q)).toTerm
        (P * ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm)
      (mulTerm P.toTerm
        (mulTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)) Q.toTerm)) := by
    have hx1 : SigmaEq (P * ((FreeSemigroup.of x * FreeSemigroup.of x) * Q)).toTerm
        (mulTerm P.toTerm (mulTerm (powSuccTerm (.var x) 1) Q.toTerm)) :=
      sigmaEq_trans (sigmaEq_toTerm_mul _ _)
        (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_toTerm_mul _ _))
    have hy1 : SigmaEq (P * ((FreeSemigroup.of y * FreeSemigroup.of y) * Q)).toTerm
        (mulTerm P.toTerm (mulTerm (powSuccTerm (.var y) 1) Q.toTerm)) :=
      sigmaEq_trans (sigmaEq_toTerm_mul _ _)
        (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_toTerm_mul _ _))
    exact sigmaEq_trans (sigmaEq_add hx1 hy1)
      (sigmaEq_trans
        (sigmaEq_left_distrib P.toTerm (mulTerm (powSuccTerm (.var x) 1) Q.toTerm)
          (mulTerm (powSuccTerm (.var y) 1) Q.toTerm)).symm
        (sigmaEq_mul (sigmaEq_refl _)
          (sigmaEq_right_distrib (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1) Q.toTerm).symm))
  have hd2 : SigmaEq
      (mulTerm P.toTerm
        (mulTerm (addTerm (powSuccTerm (.var x) 1) (powSuccTerm (.var y) 1)) Q.toTerm))
      (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
        (FreeSemigroup.of x * FreeSemigroup.of x)) *
        ((FreeSemigroup.of y * FreeSemigroup.of y) * Q))).toTerm := by
    have hsq := sigmaEq_squareSummand (powSuccTerm (.var x) 1) (.var y)
    have hmul_b : SigmaEq
        (mulTerm P.toTerm
          (mulTerm (mulTerm (powSuccTerm (powSuccTerm (.var x) 1) 1) (powSuccTerm (.var y) 1))
            Q.toTerm))
        (P * (((FreeSemigroup.of x * FreeSemigroup.of x) *
          (FreeSemigroup.of x * FreeSemigroup.of x)) *
          ((FreeSemigroup.of y * FreeSemigroup.of y) * Q))).toTerm :=
      sigmaEq_of_wordSupport_eq (by
        ext w
        simp [Term.wordSupport_mulTerm, mem_mulFinset, mul_assoc]
        tauto)
    exact sigmaEq_trans (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_mul hsq (sigmaEq_refl _))) hmul_b
  exact sigmaLe_congr (sigmaEq_refl q) (sigmaEq_trans hd1 hd2) hsum

/-- If $B_0$ satisfies $\mathbf{p} \approx \mathbf{q}$ and $(R(\mathbf{p}),
\xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain, then $(R(\mathbf{q}),
\xrightarrow{\mathbf{q}}|_{R(\mathbf{q})})$ is also a chain. -/
theorem isChain_rarePoset_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_p : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) :
    IsChain (fun a b : RarePoset q ↦ a ≤ b) Set.univ := by
  classical
  have hrare := rareLetters_eq_of_satisfies_brandtB0 h
  by_cases hdeg_p : IsDegenerate p
  · have hdeg_q : IsDegenerate q := by rw [isDegenerate_def, ← hrare]; exact hdeg_p
    intro a _ b _ hab
    exact (Finset.notMem_empty a.1 (hdeg_q ▸ a.2)).elim
  · have hdeg_q : ¬ IsDegenerate q := fun hdq ↦ hdeg_p (by rw [isDegenerate_def, hrare]; exact hdq)
    intro a _ b _ hab
    have ha_rp : a.1 ∈ rareLetters p := by rw [hrare]; exact a.2
    have hb_rp : b.1 ∈ rareLetters p := by rw [hrare]; exact b.2
    let ap : RarePoset p := ⟨a.1, ha_rp⟩
    let bp : RarePoset p := ⟨b.1, hb_rp⟩
    have hap_ne : ap ≠ bp := fun heq ↦ hab (Subtype.ext (Subtype.mk.inj heq))
    rcases hchain_p (Set.mem_univ ap) (Set.mem_univ bp) hap_ne with hle | hle
    · left
      by_contra hnot
      have hba : Precedes q b.1 a.1 := by
        by_contra hba_not
        have hanti : IsAntichain (fun u v : RarePoset q ↦ u ≤ v) ({a, b} : Set (RarePoset q)) := by
          intro u hu v hv huv hle'
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact huv rfl
          · rw [Set.mem_singleton_iff.mp hv] at hle'; exact hnot hle'
          · rw [Set.mem_singleton_iff.mp hu] at hle'; exact hba_not hle'
          · exact huv (hu.trans hv.symm)
        obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset hanti
        have haA : a ∈ A := hsubA (Set.mem_insert _ _)
        have hbA : b ∈ A := hsubA (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rcases hle with heq | ⟨w_p, hw_p, hocc_p⟩
        · exact hab (Subtype.ext heq)
        · have hq_val : q.realize (antichainVal q A) = .e12 :=
            realize_antichainVal_eq_e12 hdeg_q hA
          have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_e12 w_p (antichainVal q A)
            hocc_p (antichainVal_eq_e12_of_mem haA) (antichainVal_eq_e12_of_mem hbA)
          have hp_le := satisfies_of_sigmaLe_brandtB0 hw_p (antichainVal q A)
          rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hp_le
          have heq := h (antichainVal q A)
          rw [hq_val, ← hp_le] at heq
          cases heq
      obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := p)
        (S := {ap}) (Set.subsingleton_singleton.isAntichain (fun u v : RarePoset p ↦ u ≤ v))
      have hapA : ap ∈ A := hsubA (Set.mem_singleton _)
      have hp_val : p.realize (antichainVal p A) = .e12 := realize_antichainVal_eq_e12 hdeg_p hA
      rcases hba with heq | ⟨w_q, hw_q, hocc_q⟩
      · exact hab (Subtype.ext heq.symm)
      · have hvb : antichainVal p A b.1 = .e22 :=
          antichainVal_eq_e22_of_succ hA.1 hapA hle (fun heq ↦ hab (Subtype.ext heq))
        have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e22_e12 w_q (antichainVal p A)
          hocc_q hvb (antichainVal_eq_e12_of_mem hapA)
        have hq_le := satisfies_of_sigmaLe_brandtB0 hw_q (antichainVal p A)
        rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hq_le
        have heq := h (antichainVal p A)
        rw [hp_val, ← hq_le] at heq
        cases heq
    · right
      by_contra hnot
      have hab_q : Precedes q a.1 b.1 := by
        by_contra hab_not
        have hanti : IsAntichain (fun u v : RarePoset q ↦ u ≤ v) ({a, b} : Set (RarePoset q)) := by
          intro u hu v hv huv hle'
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact huv rfl
          · rw [Set.mem_singleton_iff.mp hv] at hle'; exact hab_not hle'
          · rw [Set.mem_singleton_iff.mp hu] at hle'; exact hnot hle'
          · exact huv (hu.trans hv.symm)
        obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset hanti
        have haA : a ∈ A := hsubA (Set.mem_insert _ _)
        have hbA : b ∈ A := hsubA (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rcases hle with heq | ⟨w_p, hw_p, hocc_p⟩
        · exact hab (Subtype.ext heq.symm)
        · have hq_val : q.realize (antichainVal q A) = .e12 :=
            realize_antichainVal_eq_e12 hdeg_q hA
          have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_e12 w_p (antichainVal q A)
            hocc_p (antichainVal_eq_e12_of_mem hbA) (antichainVal_eq_e12_of_mem haA)
          have hp_le := satisfies_of_sigmaLe_brandtB0 hw_p (antichainVal q A)
          rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hp_le
          have heq := h (antichainVal q A)
          rw [hq_val, ← hp_le] at heq
          cases heq
      obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := p)
        (S := {bp}) (Set.subsingleton_singleton.isAntichain (fun u v : RarePoset p ↦ u ≤ v))
      have hbpA : bp ∈ A := hsubA (Set.mem_singleton _)
      have hp_val : p.realize (antichainVal p A) = .e12 := realize_antichainVal_eq_e12 hdeg_p hA
      rcases hab_q with heq | ⟨w_q, hw_q, hocc_q⟩
      · exact hab (Subtype.ext heq)
      · have hva : antichainVal p A a.1 = .e22 :=
          antichainVal_eq_e22_of_succ hA.1 hbpA hle (fun heq ↦ hab (Subtype.ext heq.symm))
        have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e22_e12 w_q (antichainVal p A)
          hocc_q hva (antichainVal_eq_e12_of_mem hbpA)
        have hq_le := satisfies_of_sigmaLe_brandtB0 hw_q (antichainVal p A)
        rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hq_le
        have heq := h (antichainVal p A)
        rw [hp_val, ← hq_le] at heq
        cases heq

/-- **Lemma 6(3), Case 1** (`\label{isomorphism}`): If $B_0$ satisfies $\mathbf{p} \approx
\mathbf{q}$ and $x, y \in R(\mathbf{p})$, then $x \xrightarrow{\mathbf{p}} y$ implies
$x \xrightarrow{\mathbf{q}} y$. -/
theorem precedes_rare_of_satisfies_brandtB0 [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    {x y : α} (hx_r : x ∈ rareLetters p) (hy_r : y ∈ rareLetters p)
    (hxy : Precedes p x y) : Precedes q x y := by
  classical
  have hrare := rareLetters_eq_of_satisfies_brandtB0 h
  have hdeg_p : ¬ IsDegenerate p := fun hd ↦ by
    have hx' := hx_r; rw [hd] at hx'; exact Finset.notMem_empty x hx'
  have hdeg_q : ¬ IsDegenerate q := fun hd ↦ hdeg_p (by rw [isDegenerate_def, hrare]; exact hd)
  by_contra hnot
  have hx_ne_y : x ≠ y := fun h_eq ↦ hnot (h_eq ▸ precedes_refl q x)
  rcases hxy with rfl | ⟨w_p, hw_p, hocc_p⟩
  · exact hx_ne_y rfl
  · have hx_rq : x ∈ rareLetters q := hrare ▸ hx_r
    have hy_rq : y ∈ rareLetters q := hrare ▸ hy_r
    by_cases hyx_q : Precedes q y x
    · obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset (p := p)
        (S := {(⟨x, hx_r⟩ : RarePoset p)})
        (Set.subsingleton_singleton.isAntichain (fun u v : RarePoset p ↦ u ≤ v))
      have hxA : (⟨x, hx_r⟩ : RarePoset p) ∈ A := hsubA (Set.mem_singleton _)
      have hp_val : p.realize (antichainVal p A) = .e12 := realize_antichainVal_eq_e12 hdeg_p hA
      rcases hyx_q with rfl | ⟨w_q, hw_q, hocc_q⟩
      · exact hx_ne_y rfl
      · have hvy : antichainVal p A y = .e22 :=
          antichainVal_eq_e22_of_succ hA.1 hxA (Or.inr ⟨w_p, hw_p, hocc_p⟩) hx_ne_y
        have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e22_e12 w_q (antichainVal p A)
          hocc_q hvy (antichainVal_eq_e12_of_mem hxA)
        have hq_le := satisfies_of_sigmaLe_brandtB0 hw_q (antichainVal p A)
        rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hq_le
        have heq := h (antichainVal p A)
        rw [hp_val, ← hq_le] at heq
        cases heq
    · let xq : RarePoset q := ⟨x, hx_rq⟩
      let yq : RarePoset q := ⟨y, hy_rq⟩
      have hanti_xy :
          IsAntichain (fun a b : RarePoset q ↦ a ≤ b) ({xq, yq} : Set (RarePoset q)) := by
        intro a ha b hb hab hle
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · rw [Set.mem_singleton_iff.mp hb] at hle; exact hnot hle
        · rw [Set.mem_singleton_iff.mp ha] at hle; exact hyx_q hle
        · exact hab (ha.trans hb.symm)
      obtain ⟨A, hsubA, hA⟩ := exists_isMaxAntichain_superset hanti_xy
      have hxA : xq ∈ A := hsubA (Set.mem_insert _ _)
      have hyA : yq ∈ A := hsubA (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hq_val : q.realize (antichainVal q A) = .e12 := realize_antichainVal_eq_e12 hdeg_q hA
      have hw_zero := realize_toTerm_eq_zero_of_occursBefore_e12_e12 w_p (antichainVal q A)
        hocc_p (antichainVal_eq_e12_of_mem hxA) (antichainVal_eq_e12_of_mem hyA)
      have hp_le := satisfies_of_sigmaLe_brandtB0 hw_p (antichainVal q A)
      rw [realize_addTerm, hw_zero, BrandtB0.add_zero] at hp_le
      have heq := h (antichainVal q A)
      rw [hq_val, ← hp_le] at heq
      cases heq

end RarePosetInvariance

end Papers.arxiv_2305_17466
