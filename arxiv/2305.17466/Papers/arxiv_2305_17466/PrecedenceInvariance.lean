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

public import Papers.arxiv_2305_17466.RarePosetInvariance

/-!
# Invariance of the Precedence Quasiorder $\xrightarrow{\mathbf{p}}$ in $B_0$ (Chain Poset Case)

This module formalizes the **chain rare-letter poset special case** of Lemma 6(3)
(`\label{isomorphism}`, `main.tex:257–331`) from Section 2 of Vyacheslav Yu. Shaprynskiǐ,
*Semiring identities in the semigroup $B_0$* (`arXiv:2305.17466`): when $B_0$ satisfies an
identity $\mathbf{p} \approx \mathbf{q}$ whose rare-letter poset $(R(\mathbf{p}),
\xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain, the precedence quasiorders
${\xrightarrow{\mathbf{p}}}$ and ${\xrightarrow{\mathbf{q}}}$ coincide
(`precedes_eq_of_satisfies_brandtB0_of_isChain`,
`lemma6_invariants_of_satisfies_brandtB0_of_isChain`). The general (non-chain) statement of
Lemma 6(3) is refuted in `Counterexample.lean` (`lemma6_part3_disproof`).

## Main declarations

- `precedes_eq_of_satisfies_brandtB0_of_isChain` (chain rare-letter poset special case of
  Lemma 6(3)).
- `lemma6_invariants_of_satisfies_brandtB0_of_isChain` (chain rare-letter poset special case of
  Lemma 6).

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Lemma 6 (`\label{isomorphism}`, lines 257–331):
  `precedes_eq_of_satisfies_brandtB0_of_isChain`,
  `lemma6_invariants_of_satisfies_brandtB0_of_isChain`.

## Formalization notes

- **Sharp chain/non-chain boundary for Lemma 6(3) (`\label{isomorphism}`, lines 257–331)**:
  When $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ is a chain
  (`IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ`), every word $\mathbf{w} \ge_{\Sigma}
  \mathbf{p}$ contains all of $R(\mathbf{p})$ (`rareLetters_subset_vars_of_isChain`), and Case 3
  of the source proof (lines 305–330) succeeds
  (`precedes_eq_of_satisfies_brandtB0_of_isChain`). Without the chain hypothesis, Lemma 6(3)
  fails in general: `Counterexample.lean` (`lemma6_part3_disproof`) exhibits an explicit
  $B_0$-identity with a non-chain rare-letter poset for which
  ${\xrightarrow{\mathbf{p}}} \ne {\xrightarrow{\mathbf{q}}}$. See
  `Papers/arxiv-2305.17466/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section PrecedenceInvariance

variable {α : Type u}

private lemma precedes_imp_of_satisfies_brandtB0_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_p : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ)
    {x y : α} (hxy : Precedes p x y) : Precedes q x y := by
  classical
  have hvars := varFinset_eq_of_satisfies_brandtB0 h
  have hrare := rareLetters_eq_of_satisfies_brandtB0 h
  have hchain_q : IsChain (fun a b : RarePoset q ↦ a ≤ b) Set.univ :=
    isChain_rarePoset_of_satisfies_brandtB0 h hchain_p
  by_cases hdeg_p : IsDegenerate p
  · have hdeg_q : IsDegenerate q := by rw [isDegenerate_def, ← hrare]; exact hdeg_p
    rw [precedes_degenerate_iff hdeg_q]
    rw [precedes_degenerate_iff hdeg_p, hvars] at hxy
    exact hxy
  · have hdeg_q : ¬ IsDegenerate q := fun hdq ↦ hdeg_p (by rw [isDegenerate_def, hrare]; exact hdq)
    by_contra hnot
    have hx_ne_y : x ≠ y := fun h_eq ↦ hnot (h_eq ▸ precedes_refl q x)
    rcases hxy with rfl | ⟨w_p, hw_p, hocc_p⟩
    · exact hx_ne_y rfl
    · have hx_p : x ∈ p.varFinset := vars_subset_of_sigmaLe hw_p
        (by rcases hocc_p with ⟨l₁, l₂, l₃, heq⟩; rw [FreeSemigroup.mem_vars]; simp [heq])
      have hy_p : y ∈ p.varFinset := vars_subset_of_sigmaLe hw_p
        (by rcases hocc_p with ⟨l₁, l₂, l₃, heq⟩; rw [FreeSemigroup.mem_vars]; simp [heq])
      have hx_q : x ∈ q.varFinset := hvars ▸ hx_p
      have hy_q : y ∈ q.varFinset := hvars ▸ hy_p
      by_cases hx_r : x ∈ rareLetters p <;> by_cases hy_r : y ∈ rareLetters p
      · -- Case 1: x, y ∈ R(p) = R(q)
        have hx_rq : x ∈ rareLetters q := hrare ▸ hx_r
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
      · -- Case 2a: x ∈ R(p) = R(q), y ∉ R(p) = R(q)
        exact hnot (precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q
          (hrare ▸ hx_r) (by rwa [← hrare]) hy_q (Or.inr ⟨w_p, hw_p, hocc_p⟩))
      · -- Case 2b: x ∉ R(p) = R(q), y ∈ R(p) = R(q)
        exact hnot (precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q
          (hrare ▸ hy_r) (by rwa [← hrare]) (Or.inr ⟨w_p, hw_p, hocc_p⟩))
      · -- Case 3: x, y ∉ R(p) = R(q)
        have hx_nrq : x ∉ rareLetters q := by rwa [← hrare]
        have hy_nrq : y ∉ rareLetters q := by rwa [← hrare]
        rcases hocc_p with ⟨u₁, u₂, u₃, hw_eq⟩
        by_cases hu2_rare : ∃ z ∈ u₂, z ∈ rareLetters p
        · -- Middle factor u₂ contains a rare letter z: transitivity through z
          rcases hu2_rare with ⟨z, hzu2, hzr⟩
          rcases List.append_of_mem hzu2 with ⟨s₁, s₂, hu2_eq⟩
          have hz_rq : z ∈ rareLetters q := hrare ▸ hzr
          have hxz_q := precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hx_nrq
            (Or.inr ⟨w_p, hw_p, u₁, s₁, s₂ ++ [y] ++ u₃,
              by simp [hw_eq, hu2_eq, List.append_assoc]⟩)
          have hzy_q :=
            precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hy_nrq hy_q
              (Or.inr ⟨w_p, hw_p, u₁ ++ [x] ++ s₁, s₂, u₃,
                by simp [hw_eq, hu2_eq, List.append_assoc]⟩)
          exact hnot (precedes_trans hxz_q hzy_q)
        · -- Middle factor u₂ has no rare letters of p
          have hC_wp := rareLetters_inter_vars_isMaxChain hdeg_p hw_p
          have hR_ne : (rareLetters p).Nonempty := Finset.nonempty_iff_ne_empty.mpr hdeg_p
          rcases hR_ne with ⟨r₀, hr₀⟩
          have hr₀_wp : r₀ ∈ w_p.toList := FreeSemigroup.mem_vars.mp
            (rareLetters_subset_vars_of_isChain hchain_p hw_p hr₀)
          rw [hw_eq] at hr₀_wp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr₀_wp
          have hu1_or_u3 : (∃ z ∈ u₁, z ∈ rareLetters p) ∨ (∃ z ∈ u₃, z ∈ rareLetters p) := by
            rcases hr₀_wp with (((h1 | h2) | h3) | h4) | h5
            · exact Or.inl ⟨r₀, h1, hr₀⟩
            · exact (hx_r (h2 ▸ hr₀)).elim
            · exact (hu2_rare ⟨r₀, h3, hr₀⟩).elim
            · exact (hy_r (h4 ▸ hr₀)).elim
            · exact Or.inr ⟨r₀, h5, hr₀⟩
          have h_min_combine : ∀ (z : α) (hz_rp : z ∈ rareLetters p),
              (∀ r ∈ rareLetters p, Precedes p r z → r = z) →
              Precedes p x z → Precedes p y z → Precedes q x y := by
            intro z hz_rp hz_min hxz_p hzy_p
            have hz_rq : z ∈ rareLetters q := hrare ▸ hz_rp
            have hxz_q :=
              precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hx_nrq hxz_p
            have hyz_q :=
              precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hy_nrq hzy_p
            have hxz_ne : x ≠ z := fun h_eq ↦ hx_nrq (h_eq ▸ hz_rq)
            have hyz_ne : y ≠ z := fun h_eq ↦ hy_nrq (h_eq ▸ hz_rq)
            rcases hxz_q with rfl | ⟨wx, hwx, w₁, w₂, w₃, hwx_eq⟩
            · exact (hxz_ne rfl).elim
            · rcases hyz_q with rfl | ⟨wy, hwy, s₁, s₂, s₃, hwy_eq⟩
              · exact (hyz_ne rfl).elim
              · have hwx_no : ∀ r ∈ w₁ ++ [x] ++ w₂, ¬ IsRare q r := by
                  intro r hr hrr
                  have hr_rq : r ∈ rareLetters q := mem_rareLetters.mpr hrr
                  have hr_rp : r ∈ rareLetters p := hrare ▸ hr_rq
                  have hrz_q : Precedes q r z := by
                    simp only [List.mem_append, List.mem_singleton] at hr
                    rcases hr with (hr1 | rfl) | hr2
                    · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hw1⟩
                      exact Or.inr ⟨wx, hwx, t₁, t₂ ++ [x] ++ w₂, w₃,
                        by simp [hwx_eq, hw1, List.append_assoc]⟩
                    · exact (hx_r hr_rp).elim
                    · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hw2⟩
                      exact Or.inr ⟨wx, hwx, w₁ ++ [x] ++ t₁, t₂, w₃,
                        by simp [hwx_eq, hw2, List.append_assoc]⟩
                  have hrz_p := precedes_rare_of_satisfies_brandtB0 h.symm hr_rq hz_rq hrz_q
                  have hrz_eq := hz_min r hr_rp hrz_p
                  subst hrz_eq
                  simp only [List.mem_append, List.mem_singleton] at hr
                  rcases hr with (hr1 | rfl) | hr2
                  · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hw1⟩
                    exact hrr.2 wx hwx ⟨t₁, t₂ ++ [x] ++ w₂, w₃,
                      by simp [hwx_eq, hw1, List.append_assoc]⟩
                  · exact hxz_ne rfl
                  · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hw2⟩
                    exact hrr.2 wx hwx ⟨w₁ ++ [x] ++ t₁, t₂, w₃,
                      by simp [hwx_eq, hw2, List.append_assoc]⟩
                have hwy_no : ∀ r ∈ s₁ ++ [y] ++ s₂, ¬ IsRare q r := by
                  intro r hr hrr
                  have hr_rq : r ∈ rareLetters q := mem_rareLetters.mpr hrr
                  have hr_rp : r ∈ rareLetters p := hrare ▸ hr_rq
                  have hrz_q : Precedes q r z := by
                    simp only [List.mem_append, List.mem_singleton] at hr
                    rcases hr with (hr1 | rfl) | hr2
                    · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hs1⟩
                      exact Or.inr ⟨wy, hwy, t₁, t₂ ++ [y] ++ s₂, s₃,
                        by simp [hwy_eq, hs1, List.append_assoc]⟩
                    · exact (hy_r hr_rp).elim
                    · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hs2⟩
                      exact Or.inr ⟨wy, hwy, s₁ ++ [y] ++ t₁, t₂, s₃,
                        by simp [hwy_eq, hs2, List.append_assoc]⟩
                  have hrz_p := precedes_rare_of_satisfies_brandtB0 h.symm hr_rq hz_rq hrz_q
                  have hrz_eq := hz_min r hr_rp hrz_p
                  subst hrz_eq
                  simp only [List.mem_append, List.mem_singleton] at hr
                  rcases hr with (hr1 | rfl) | hr2
                  · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hs1⟩
                    exact hrr.2 wy hwy ⟨t₁, t₂ ++ [y] ++ s₂, s₃,
                      by simp [hwy_eq, hs1, List.append_assoc]⟩
                  · exact hyz_ne rfl
                  · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hs2⟩
                    exact hrr.2 wy hwy ⟨s₁ ++ [y] ++ t₁, t₂, s₃,
                      by simp [hwy_eq, hs2, List.append_assoc]⟩
                have hwx_sq := squaring_lemma [] (w₁ ++ [x] ++ w₂) ([z] ++ w₃)
                  (by simp) (by simp)
                  (by have heq : FreeSemigroup.ofList ([] ++ (w₁ ++ [x] ++ w₂) ++ ([z] ++ w₃))
                        (by simp) = wx :=
                        FreeSemigroup.toList_injective (by simp [hwx_eq, List.append_assoc])
                      rw [heq]; exact hwx)
                  hwx_no
                have hwy_sq := squaring_lemma [] (s₁ ++ [y] ++ s₂) ([z] ++ s₃)
                  (by simp) (by simp)
                  (by have heq : FreeSemigroup.ofList ([] ++ (s₁ ++ [y] ++ s₂) ++ ([z] ++ s₃))
                        (by simp) = wy :=
                        FreeSemigroup.toList_injective (by simp [hwy_eq, List.append_assoc])
                      rw [heq]; exact hwy)
                  hwy_no
                have hwx_x2z : SigmaLe q
                    (FreeSemigroup.ofList ([x, x] ++ ([z] ++ w₃)) (by simp)).toTerm := by
                  have h1 : SigmaLe q (FreeSemigroup.ofList ((sqList w₁ ++ [x, x] ++ sqList w₂) ++
                      ([z] ++ w₃)) (by simp)).toTerm := by
                    have heq : FreeSemigroup.ofList ([] ++ sqList (w₁ ++ [x] ++ w₂) ++ ([z] ++ w₃))
                        (by simp) = FreeSemigroup.ofList ((sqList w₁ ++ [x, x] ++ sqList w₂) ++
                        ([z] ++ w₃)) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    rwa [heq] at hwx_sq
                  have h2 := sigmaLe_sqList_infix (sqList w₁ ++ [x, x]) w₂ ([z] ++ w₃)
                    (by simp) (by simp)
                  have h3 := sigmaLe_sqList_prefix w₁ ([x, x] ++ ([z] ++ w₃)) (by simp)
                  have heq2 :
                      FreeSemigroup.ofList ((sqList w₁ ++ [x, x]) ++ ([z] ++ w₃)) (by simp) =
                      FreeSemigroup.ofList (sqList w₁ ++ ([x, x] ++ ([z] ++ w₃))) (by simp) :=
                    FreeSemigroup.toList_injective (by simp [List.append_assoc])
                  exact sigmaLe_trans h1 (sigmaLe_trans h2 (heq2 ▸ h3))
                have hwy_y2z : SigmaLe q
                    (FreeSemigroup.ofList ([y, y] ++ ([z] ++ s₃)) (by simp)).toTerm := by
                  have h1 : SigmaLe q (FreeSemigroup.ofList ((sqList s₁ ++ [y, y] ++ sqList s₂) ++
                      ([z] ++ s₃)) (by simp)).toTerm := by
                    have heq : FreeSemigroup.ofList ([] ++ sqList (s₁ ++ [y] ++ s₂) ++ ([z] ++ s₃))
                        (by simp) = FreeSemigroup.ofList ((sqList s₁ ++ [y, y] ++ sqList s₂) ++
                        ([z] ++ s₃)) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    rwa [heq] at hwy_sq
                  have h2 := sigmaLe_sqList_infix (sqList s₁ ++ [y, y]) s₂ ([z] ++ s₃)
                    (by simp) (by simp)
                  have h3 := sigmaLe_sqList_prefix s₁ ([y, y] ++ ([z] ++ s₃)) (by simp)
                  have heq2 :
                      FreeSemigroup.ofList ((sqList s₁ ++ [y, y]) ++ ([z] ++ s₃)) (by simp) =
                      FreeSemigroup.ofList (sqList s₁ ++ ([y, y] ++ ([z] ++ s₃))) (by simp) :=
                    FreeSemigroup.toList_injective (by simp [List.append_assoc])
                  exact sigmaLe_trans h1 (sigmaLe_trans h2 (heq2 ▸ h3))
                have hcross := sigmaLe_crossing_list [y, y] (FreeSemigroup.of z) s₃ [x, x] w₃
                have hw_y2zw3 : SigmaLe q
                    (FreeSemigroup.wrapList [y, y] (FreeSemigroup.of z) w₃).toTerm := by
                  have heq1 : FreeSemigroup.ofList ([y, y] ++ ([z] ++ s₃)) (by simp) =
                      FreeSemigroup.wrapList [y, y] (FreeSemigroup.of z) s₃ :=
                    FreeSemigroup.toList_injective (by simp)
                  have heq2 : FreeSemigroup.ofList ([x, x] ++ ([z] ++ w₃)) (by simp) =
                      FreeSemigroup.wrapList [x, x] (FreeSemigroup.of z) w₃ :=
                    FreeSemigroup.toList_injective (by simp)
                  exact sigmaLe_trans
                    (sigmaLe_add_of_sigmaLe (heq1 ▸ hwy_y2z) (heq2 ▸ hwx_x2z)) hcross
                let zw3 : FreeSemigroup α := FreeSemigroup.wrapList [] (FreeSemigroup.of z) w₃
                have hx2_zw3 : FreeSemigroup.ofList ([x, x] ++ ([z] ++ w₃)) (by simp) =
                    (FreeSemigroup.of x * FreeSemigroup.of x) * zw3 :=
                  FreeSemigroup.toList_injective (by simp [zw3])
                have hy2_zw3 : FreeSemigroup.wrapList [y, y] (FreeSemigroup.of z) w₃ =
                    (FreeSemigroup.of y * FreeSemigroup.of y) * zw3 :=
                  FreeSemigroup.toList_injective (by simp [zw3])
                have hbig := sigmaLe_combine_x2Q_y2Q_into_x4y2Q zw3 x y
                  (hx2_zw3 ▸ hwx_x2z) (hy2_zw3 ▸ hw_y2zw3)
                exact Or.inr ⟨_, hbig, [], [x, x, x], [y] ++ zw3.toList, by simp⟩
          by_cases hu1_rare : ∃ z ∈ u₁, z ∈ rareLetters p
          · rcases exists_last_in_rare (rareLetters p) u₁ hu1_rare with
              ⟨v₁, z, v₂, hu1_eq, hz_rp, hv2_no⟩
            by_cases hu3_rare : ∃ r ∈ u₃, r ∈ rareLetters p
            · -- Subcase 3.3: both u₁ and u₃ contain rare letters
              rcases exists_first_in_rare (rareLetters p) u₃ hu3_rare with
                ⟨w₁, t, w₂, hu3_eq, ht_rp, hw1_no⟩
              have hw_full :
                  w_p.toList = v₁ ++ [z] ++ v₂ ++ [x] ++ u₂ ++ [y] ++ w₁ ++ [t] ++ w₂ := by
                simp [hw_eq, hu1_eq, hu3_eq, List.append_assoc]
              have hzx_p : Precedes p z x :=
                Or.inr ⟨w_p, hw_p, v₁, v₂, u₂ ++ [y] ++ w₁ ++ [t] ++ w₂,
                  by simp [hw_full, List.append_assoc]⟩
              have hzy_p : Precedes p z y :=
                Or.inr ⟨w_p, hw_p, v₁, v₂ ++ [x] ++ u₂, w₁ ++ [t] ++ w₂,
                  by simp [hw_full, List.append_assoc]⟩
              have hxt_p : Precedes p x t :=
                Or.inr ⟨w_p, hw_p, v₁ ++ [z] ++ v₂, u₂ ++ [y] ++ w₁, w₂,
                  by simp [hw_full, List.append_assoc]⟩
              have hyt_p : Precedes p y t :=
                Or.inr ⟨w_p, hw_p, v₁ ++ [z] ++ v₂ ++ [x] ++ u₂, w₁, w₂,
                  by simp [hw_full, List.append_assoc]⟩
              have hz_rq : z ∈ rareLetters q := hrare ▸ hz_rp
              have ht_rq : t ∈ rareLetters q := hrare ▸ ht_rp
              have hzx_q :=
                precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hx_nrq hx_q hzx_p
              have hzy_q :=
                precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hy_nrq hy_q hzy_p
              have hxt_q :=
                precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q ht_rq hx_nrq hxt_p
              have hyt_q :=
                precedes_to_rare_of_not_rare_of_isChain h hchain_q hdeg_q ht_rq hy_nrq hyt_p
              have hzx_ne : z ≠ x := fun h_eq ↦ hx_nrq (h_eq ▸ hz_rq)
              have hzy_ne : z ≠ y := fun h_eq ↦ hy_nrq (h_eq ▸ hz_rq)
              have hxt_ne : x ≠ t := fun h_eq ↦ hx_nrq (h_eq.symm ▸ ht_rq)
              have hyt_ne : y ≠ t := fun h_eq ↦ hy_nrq (h_eq.symm ▸ ht_rq)
              rcases hzx_q with rfl | ⟨wzx, hwzx, r₁, r₂, r₃, hwzx_eq⟩
              · exact (hzx_ne rfl).elim
              · rcases hxt_q with rfl | ⟨wxt, hwxt, r₄, r₅, r₆, hwxt_eq⟩
                · exact (hxt_ne rfl).elim
                · rcases hzy_q with rfl | ⟨wzy, hwzy, s₁, s₂, s₃, hwzy_eq⟩
                  · exact (hzy_ne rfl).elim
                  · rcases hyt_q with rfl | ⟨wyt, hwyt, s₄, s₅, s₆, hwyt_eq⟩
                    · exact (hyt_ne rfl).elim
                    · have hcov_zt : ∀ m : α, m ∈ rareLetters p → Precedes p z m → Precedes p m t →
                          m = z ∨ m = t := by
                        intro m hm_rp hzm hmt
                        by_contra hne_both
                        push Not at hne_both
                        let mc : RarePoset p := ⟨m, hm_rp⟩
                        have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b)
                            (insert mc {a : RarePoset p | a.1 ∈ w_p.vars}) := by
                          refine hC_wp.1.insert fun c hc _ ↦ ?_
                          have hc_mem : c.1 ∈ w_p.toList := FreeSemigroup.mem_vars.mp hc
                          rw [hw_full] at hc_mem
                          simp only [List.mem_append, List.mem_singleton] at hc_mem
                          rcases hc_mem with
                            (((((((hc1 | hc_z) | hc2) | hc_x) | hc3) | hc_y) | hc4) | hc_t) | hc5
                          · rcases List.append_of_mem hc1 with ⟨a₁, a₂, hca⟩
                            have hcz : Precedes p c.1 z :=
                              Or.inr ⟨w_p, hw_p, a₁, a₂, v₂ ++ [x] ++ u₂ ++ [y] ++ w₁ ++ [t] ++ w₂,
                                by simp [hw_full, hca, List.append_assoc]⟩
                            exact Or.inr (precedes_trans hcz hzm)
                          · exact Or.inr
                              (by change Precedes p c.1 mc.1; dsimp [mc]; rw [hc_z]; exact hzm)
                          · exact (hv2_no c.1 hc2 c.2).elim
                          · exact (hx_r (hc_x ▸ c.2)).elim
                          · exact (hu2_rare ⟨c.1, hc3, c.2⟩).elim
                          · exact (hy_r (hc_y ▸ c.2)).elim
                          · exact (hw1_no c.1 hc4 c.2).elim
                          · exact Or.inl
                              (by change Precedes p mc.1 c.1; dsimp [mc]; rw [hc_t]; exact hmt)
                          · rcases List.append_of_mem hc5 with ⟨a₁, a₂, hca⟩
                            have htc : Precedes p t c.1 :=
                              Or.inr ⟨w_p, hw_p, v₁ ++ [z] ++ v₂ ++ [x] ++ u₂ ++ [y] ++ w₁, a₁, a₂,
                                by simp [hw_full, hca, List.append_assoc]⟩
                            exact Or.inl (precedes_trans hmt htc)
                        have heq_ch := hC_wp.2 hch (Set.subset_insert _ _)
                        have hmc_in : mc ∈ {a : RarePoset p | a.1 ∈ w_p.vars} :=
                          heq_ch ▸ Set.mem_insert _ _
                        have hm_w : m ∈ w_p.toList := FreeSemigroup.mem_vars.mp hmc_in
                        rw [hw_full] at hm_w
                        simp only [List.mem_append, List.mem_singleton] at hm_w
                        rcases hm_w with
                          (((((((hm1 | hm_z) | hm2) | hm_x) | hm3) | hm_y) | hm4) | hm_t) | hm5
                        · rcases List.append_of_mem hm1 with ⟨a₁, a₂, hma⟩
                          have hmz : Precedes p m z :=
                            Or.inr ⟨w_p, hw_p, a₁, a₂, v₂ ++ [x] ++ u₂ ++ [y] ++ w₁ ++ [t] ++ w₂,
                              by simp [hw_full, hma, List.append_assoc]⟩
                          exact hne_both.1
                            (precedes_antisymm_of_isRare (mem_rareLetters.mp hm_rp) hmz hzm)
                        · exact hne_both.1 hm_z
                        · exact hv2_no m hm2 hm_rp
                        · exact hx_r (hm_x ▸ hm_rp)
                        · exact hu2_rare ⟨m, hm3, hm_rp⟩
                        · exact hy_r (hm_y ▸ hm_rp)
                        · exact hw1_no m hm4 hm_rp
                        · exact hne_both.2 hm_t
                        · rcases List.append_of_mem hm5 with ⟨a₁, a₂, hma⟩
                          have htm : Precedes p t m :=
                            Or.inr ⟨w_p, hw_p, v₁ ++ [z] ++ v₂ ++ [x] ++ u₂ ++ [y] ++ w₁, a₁, a₂,
                              by simp [hw_full, hma, List.append_assoc]⟩
                          exact hne_both.2
                            (precedes_antisymm_of_isRare (mem_rareLetters.mp hm_rp) hmt htm)
                      have hcov_q_zt : ∀ m ∈ rareLetters q, Precedes q z m → Precedes q m t →
                          m = z ∨ m = t := fun m hm hzm hmt ↦
                        hcov_zt m (hrare ▸ hm)
                          (precedes_rare_of_satisfies_brandtB0 h.symm hz_rq hm hzm)
                          (precedes_rare_of_satisfies_brandtB0 h.symm hm ht_rq hmt)
                      have hr2_no : ∀ r ∈ r₂, ¬ IsRare q r := by
                        intro r hr hrr
                        rcases List.append_of_mem hr with ⟨a₁, a₂, hr2⟩
                        have hzr : Precedes q z r :=
                          Or.inr ⟨wzx, hwzx, r₁, a₁, a₂ ++ [x] ++ r₃,
                            by simp [hwzx_eq, hr2, List.append_assoc]⟩
                        have hrt : Precedes q r t := precedes_trans
                          (Or.inr ⟨wzx, hwzx, r₁ ++ [z] ++ a₁, a₂, r₃,
                            by simp [hwzx_eq, hr2, List.append_assoc]⟩)
                          (Or.inr ⟨wxt, hwxt, r₄, r₅, r₆, hwxt_eq⟩)
                        rcases hcov_q_zt r (mem_rareLetters.mpr hrr) hzr hrt with rfl | h_eq
                        · exact (mem_rareLetters.mp hz_rq).2 wzx hwzx
                            ⟨r₁, a₁, a₂ ++ [x] ++ r₃, by simp [hwzx_eq, hr2, List.append_assoc]⟩
                        · subst h_eq
                          exact hxt_ne (precedes_antisymm_of_isRare (mem_rareLetters.mp ht_rq)
                            (Or.inr ⟨wzx, hwzx, r₁ ++ [z] ++ a₁, a₂, r₃,
                              by simp [hwzx_eq, hr2, List.append_assoc]⟩)
                            (Or.inr ⟨wxt, hwxt, r₄, r₅, r₆, hwxt_eq⟩)).symm
                      have hr5_no : ∀ r ∈ r₅, ¬ IsRare q r := by
                        intro r hr hrr
                        rcases List.append_of_mem hr with ⟨a₁, a₂, hr5⟩
                        have hzr : Precedes q z r := precedes_trans
                          (Or.inr ⟨wzx, hwzx, r₁, r₂, r₃, hwzx_eq⟩)
                          (Or.inr ⟨wxt, hwxt, r₄, a₁, a₂ ++ [t] ++ r₆,
                            by simp [hwxt_eq, hr5, List.append_assoc]⟩)
                        have hrt : Precedes q r t :=
                          Or.inr ⟨wxt, hwxt, r₄ ++ [x] ++ a₁, a₂, r₆,
                            by simp [hwxt_eq, hr5, List.append_assoc]⟩
                        rcases hcov_q_zt r (mem_rareLetters.mpr hrr) hzr hrt with rfl | h_eq
                        · exact hzx_ne (precedes_antisymm_of_isRare (mem_rareLetters.mp hz_rq)
                            (Or.inr ⟨wzx, hwzx, r₁, r₂, r₃, hwzx_eq⟩)
                            (Or.inr ⟨wxt, hwxt, r₄, a₁, a₂ ++ [t] ++ r₆,
                              by simp [hwxt_eq, hr5, List.append_assoc]⟩))
                        · subst h_eq
                          exact (mem_rareLetters.mp ht_rq).2 wxt hwxt
                            ⟨r₄ ++ [x] ++ a₁, a₂, r₆, by simp [hwxt_eq, hr5, List.append_assoc]⟩
                      have hs2_no : ∀ r ∈ s₂, ¬ IsRare q r := by
                        intro r hr hrr
                        rcases List.append_of_mem hr with ⟨a₁, a₂, hs2⟩
                        have hzr : Precedes q z r :=
                          Or.inr ⟨wzy, hwzy, s₁, a₁, a₂ ++ [y] ++ s₃,
                            by simp [hwzy_eq, hs2, List.append_assoc]⟩
                        have hrt : Precedes q r t := precedes_trans
                          (Or.inr ⟨wzy, hwzy, s₁ ++ [z] ++ a₁, a₂, s₃,
                            by simp [hwzy_eq, hs2, List.append_assoc]⟩)
                          (Or.inr ⟨wyt, hwyt, s₄, s₅, s₆, hwyt_eq⟩)
                        rcases hcov_q_zt r (mem_rareLetters.mpr hrr) hzr hrt with rfl | h_eq
                        · exact (mem_rareLetters.mp hz_rq).2 wzy hwzy
                            ⟨s₁, a₁, a₂ ++ [y] ++ s₃, by simp [hwzy_eq, hs2, List.append_assoc]⟩
                        · subst h_eq
                          exact hyt_ne (precedes_antisymm_of_isRare (mem_rareLetters.mp ht_rq)
                            (Or.inr ⟨wzy, hwzy, s₁ ++ [z] ++ a₁, a₂, s₃,
                              by simp [hwzy_eq, hs2, List.append_assoc]⟩)
                            (Or.inr ⟨wyt, hwyt, s₄, s₅, s₆, hwyt_eq⟩)).symm
                      have hs5_no : ∀ r ∈ s₅, ¬ IsRare q r := by
                        intro r hr hrr
                        rcases List.append_of_mem hr with ⟨a₁, a₂, hs5⟩
                        have hzr : Precedes q z r := precedes_trans
                          (Or.inr ⟨wzy, hwzy, s₁, s₂, s₃, hwzy_eq⟩)
                          (Or.inr ⟨wyt, hwyt, s₄, a₁, a₂ ++ [t] ++ s₆,
                            by simp [hwyt_eq, hs5, List.append_assoc]⟩)
                        have hrt : Precedes q r t :=
                          Or.inr ⟨wyt, hwyt, s₄ ++ [y] ++ a₁, a₂, s₆,
                            by simp [hwyt_eq, hs5, List.append_assoc]⟩
                        rcases hcov_q_zt r (mem_rareLetters.mpr hrr) hzr hrt with rfl | h_eq
                        · exact hzy_ne (precedes_antisymm_of_isRare (mem_rareLetters.mp hz_rq)
                            (Or.inr ⟨wzy, hwzy, s₁, s₂, s₃, hwzy_eq⟩)
                            (Or.inr ⟨wyt, hwyt, s₄, a₁, a₂ ++ [t] ++ s₆,
                              by simp [hwyt_eq, hs5, List.append_assoc]⟩))
                        · subst h_eq
                          exact (mem_rareLetters.mp ht_rq).2 wyt hwyt
                            ⟨s₄ ++ [y] ++ a₁, a₂, s₆, by simp [hwyt_eq, hs5, List.append_assoc]⟩
                      have hwzx_sq := squaring_lemma (p := q) (r₁ ++ [z]) (r₂ ++ [x]) r₃
                        (by simp) (by simp)
                        (by have heq : FreeSemigroup.ofList ((r₁ ++ [z]) ++ (r₂ ++ [x]) ++ r₃)
                              (by simp) = wzx :=
                              FreeSemigroup.toList_injective (by simp [hwzx_eq, List.append_assoc])
                            rw [heq]; exact hwzx)
                        (fun r hr hrr ↦ by
                          simp only [List.mem_append, List.mem_singleton] at hr
                          rcases hr with hr1 | rfl
                          · exact hr2_no r hr1 hrr
                          · exact hx_nrq (mem_rareLetters.mpr hrr))
                      have hwxt_sq := squaring_lemma (p := q) r₄ ([x] ++ r₅) ([t] ++ r₆)
                        (by simp) (by simp)
                        (by have heq : FreeSemigroup.ofList (r₄ ++ ([x] ++ r₅) ++ ([t] ++ r₆))
                              (by simp) = wxt :=
                              FreeSemigroup.toList_injective (by simp [hwxt_eq, List.append_assoc])
                            rw [heq]; exact hwxt)
                        (fun r hr hrr ↦ by
                          simp only [List.mem_append, List.mem_singleton] at hr
                          rcases hr with rfl | hr2
                          · exact hx_nrq (mem_rareLetters.mpr hrr)
                          · exact hr5_no r hr2 hrr)
                      have hwzy_sq := squaring_lemma (p := q) (s₁ ++ [z]) (s₂ ++ [y]) s₃
                        (by simp) (by simp)
                        (by have heq : FreeSemigroup.ofList ((s₁ ++ [z]) ++ (s₂ ++ [y]) ++ s₃)
                              (by simp) = wzy :=
                              FreeSemigroup.toList_injective (by simp [hwzy_eq, List.append_assoc])
                            rw [heq]; exact hwzy)
                        (fun r hr hrr ↦ by
                          simp only [List.mem_append, List.mem_singleton] at hr
                          rcases hr with hr1 | rfl
                          · exact hs2_no r hr1 hrr
                          · exact hy_nrq (mem_rareLetters.mpr hrr))
                      have hwyt_sq := squaring_lemma (p := q) s₄ ([y] ++ s₅) ([t] ++ s₆)
                        (by simp) (by simp)
                        (by have heq : FreeSemigroup.ofList (s₄ ++ ([y] ++ s₅) ++ ([t] ++ s₆))
                              (by simp) = wyt :=
                              FreeSemigroup.toList_injective (by simp [hwyt_eq, List.append_assoc])
                            rw [heq]; exact hwyt)
                        (fun r hr hrr ↦ by
                          simp only [List.mem_append, List.mem_singleton] at hr
                          rcases hr with rfl | hr2
                          · exact hy_nrq (mem_rareLetters.mpr hrr)
                          · exact hs5_no r hr2 hrr)
                      have h1_zx2 : SigmaLe q
                          (FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x)
                            ([x] ++ r₃)).toTerm := by
                        have heq : FreeSemigroup.ofList ((r₁ ++ [z]) ++ sqList (r₂ ++ [x]) ++ r₃)
                            (by simp) = FreeSemigroup.ofList ((r₁ ++ [z]) ++ sqList r₂ ++
                            ([x, x] ++ r₃)) (by simp) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        have hdel := sigmaLe_sqList_infix (r₁ ++ [z]) r₂ ([x, x] ++ r₃)
                          (by simp) (by simp)
                        have heq2 : FreeSemigroup.ofList ((r₁ ++ [z]) ++ ([x, x] ++ r₃)) (by simp) =
                            FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x) ([x] ++ r₃) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        exact heq2 ▸ sigmaLe_trans (heq ▸ hwzx_sq) hdel
                      have h2_x2t : SigmaLe q
                          (FreeSemigroup.wrapList r₄ (FreeSemigroup.of x)
                            ([x, t] ++ r₆)).toTerm := by
                        have heq : FreeSemigroup.ofList (r₄ ++ sqList ([x] ++ r₅) ++ ([t] ++ r₆))
                            (by simp) = FreeSemigroup.ofList ((r₄ ++ [x, x]) ++ sqList r₅ ++
                            ([t] ++ r₆)) (by simp) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        have hdel := sigmaLe_sqList_infix (r₄ ++ [x, x]) r₅ ([t] ++ r₆)
                          (by simp) (by simp)
                        have heq2 : FreeSemigroup.ofList ((r₄ ++ [x, x]) ++ ([t] ++ r₆)) (by simp) =
                            FreeSemigroup.wrapList r₄ (FreeSemigroup.of x) ([x, t] ++ r₆) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        exact heq2 ▸ sigmaLe_trans (heq ▸ hwxt_sq) hdel
                      have h_zx2t : SigmaLe q
                          (FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x)
                            ([x, t] ++ r₆)).toTerm :=
                        sigmaLe_trans (sigmaLe_add_of_sigmaLe h1_zx2 h2_x2t)
                          (sigmaLe_crossing_list (r₁ ++ [z]) (FreeSemigroup.of x) ([x] ++ r₃)
                            r₄ ([x, t] ++ r₆))
                      have h3_zy2 : SigmaLe q
                          (FreeSemigroup.wrapList (s₁ ++ [z]) (FreeSemigroup.of y)
                            ([y] ++ s₃)).toTerm := by
                        have heq : FreeSemigroup.ofList ((s₁ ++ [z]) ++ sqList (s₂ ++ [y]) ++ s₃)
                            (by simp) = FreeSemigroup.ofList ((s₁ ++ [z]) ++ sqList s₂ ++
                            ([y, y] ++ s₃)) (by simp) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        have hdel := sigmaLe_sqList_infix (s₁ ++ [z]) s₂ ([y, y] ++ s₃)
                          (by simp) (by simp)
                        have heq2 : FreeSemigroup.ofList ((s₁ ++ [z]) ++ ([y, y] ++ s₃)) (by simp) =
                            FreeSemigroup.wrapList (s₁ ++ [z]) (FreeSemigroup.of y) ([y] ++ s₃) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        exact heq2 ▸ sigmaLe_trans (heq ▸ hwzy_sq) hdel
                      have h4_y2t : SigmaLe q
                          (FreeSemigroup.wrapList s₄ (FreeSemigroup.of y)
                            ([y, t] ++ s₆)).toTerm := by
                        have heq : FreeSemigroup.ofList (s₄ ++ sqList ([y] ++ s₅) ++ ([t] ++ s₆))
                            (by simp) = FreeSemigroup.ofList ((s₄ ++ [y, y]) ++ sqList s₅ ++
                            ([t] ++ s₆)) (by simp) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        have hdel := sigmaLe_sqList_infix (s₄ ++ [y, y]) s₅ ([t] ++ s₆)
                          (by simp) (by simp)
                        have heq2 : FreeSemigroup.ofList ((s₄ ++ [y, y]) ++ ([t] ++ s₆)) (by simp) =
                            FreeSemigroup.wrapList s₄ (FreeSemigroup.of y) ([y, t] ++ s₆) :=
                          FreeSemigroup.toList_injective (by simp [List.append_assoc])
                        exact heq2 ▸ sigmaLe_trans (heq ▸ hwyt_sq) hdel
                      have h_zy2t : SigmaLe q
                          (FreeSemigroup.wrapList (s₁ ++ [z]) (FreeSemigroup.of y)
                            ([y, t] ++ s₆)).toTerm :=
                        sigmaLe_trans (sigmaLe_add_of_sigmaLe h3_zy2 h4_y2t)
                          (sigmaLe_crossing_list (s₁ ++ [z]) (FreeSemigroup.of y) ([y] ++ s₃)
                            s₄ ([y, t] ++ s₆))
                      have h_zx2t_z : FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x)
                          ([x, t] ++ r₆) =
                          FreeSemigroup.wrapList r₁ (FreeSemigroup.of z) ([x, x, t] ++ r₆) :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      have h_zy2t_z : FreeSemigroup.wrapList (s₁ ++ [z]) (FreeSemigroup.of y)
                          ([y, t] ++ s₆) =
                          FreeSemigroup.wrapList s₁ (FreeSemigroup.of z) ([y, y, t] ++ s₆) :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      have h_r1_zy2t : SigmaLe q
                          (FreeSemigroup.wrapList r₁ (FreeSemigroup.of z)
                            ([y, y, t] ++ s₆)).toTerm :=
                        sigmaLe_trans
                          (sigmaLe_add_of_sigmaLe (h_zx2t_z ▸ h_zx2t) (h_zy2t_z ▸ h_zy2t))
                          (sigmaLe_crossing_list r₁ (FreeSemigroup.of z) ([x, x, t] ++ r₆)
                            s₁ ([y, y, t] ++ s₆))
                      have h_zx2t_t : FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x)
                          ([x, t] ++ r₆) =
                          FreeSemigroup.wrapList (r₁ ++ [z, x, x]) (FreeSemigroup.of t) r₆ :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      have h_r1_zy2t_t : FreeSemigroup.wrapList r₁ (FreeSemigroup.of z)
                          ([y, y, t] ++ s₆) =
                          FreeSemigroup.wrapList (r₁ ++ [z, y, y]) (FreeSemigroup.of t) s₆ :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      have h_aligned_y2 : SigmaLe q
                          (FreeSemigroup.wrapList (r₁ ++ [z, y, y]) (FreeSemigroup.of t)
                            r₆).toTerm :=
                        sigmaLe_trans
                          (sigmaLe_add_of_sigmaLe (h_r1_zy2t_t ▸ h_r1_zy2t) (h_zx2t_t ▸ h_zx2t))
                          (sigmaLe_crossing_list (r₁ ++ [z, y, y]) (FreeSemigroup.of t) s₆
                            (r₁ ++ [z, x, x]) r₆)
                      let P_w : FreeSemigroup α := FreeSemigroup.ofList (r₁ ++ [z]) (by simp)
                      let Q_w : FreeSemigroup α := FreeSemigroup.ofList ([t] ++ r₆) (by simp)
                      have hPx2Q : P_w * ((FreeSemigroup.of x * FreeSemigroup.of x) * Q_w) =
                          FreeSemigroup.wrapList (r₁ ++ [z]) (FreeSemigroup.of x)
                            ([x, t] ++ r₆) :=
                        FreeSemigroup.toList_injective (by simp [P_w, Q_w, List.append_assoc])
                      have hPy2Q : P_w * ((FreeSemigroup.of y * FreeSemigroup.of y) * Q_w) =
                          FreeSemigroup.wrapList (r₁ ++ [z, y, y]) (FreeSemigroup.of t) r₆ :=
                        FreeSemigroup.toList_injective (by simp [P_w, Q_w, List.append_assoc])
                      have hbig := sigmaLe_combine_Px2Q_Py2Q_into_Px4y2Q P_w Q_w x y
                        (hPx2Q ▸ h_zx2t) (hPy2Q ▸ h_aligned_y2)
                      exact hnot (Or.inr ⟨_, hbig,
                        r₁ ++ [z], [x, x, x], [y] ++ Q_w.toList, by simp [P_w, List.append_assoc]⟩)
            · -- Subcase 3.2: u₃ has no rare letters, u₁ has last rare letter z (maximal in R(p))
              have hw_full : w_p.toList = v₁ ++ [z] ++ (v₂ ++ [x] ++ u₂ ++ [y] ++ u₃) := by
                simp [hw_eq, hu1_eq, List.append_assoc]
              have hzx_p : Precedes p z x :=
                Or.inr ⟨w_p, hw_p, v₁, v₂, u₂ ++ [y] ++ u₃, by simp [hw_full, List.append_assoc]⟩
              have hzy_p : Precedes p z y :=
                Or.inr ⟨w_p, hw_p, v₁, v₂ ++ [x] ++ u₂, u₃, by simp [hw_full, List.append_assoc]⟩
              have hz_max : ∀ r ∈ rareLetters p, Precedes p z r → r = z := by
                intro r hr hzr
                have hr_wp : r ∈ w_p.toList := FreeSemigroup.mem_vars.mp
                  (rareLetters_subset_vars_of_isChain hchain_p hw_p hr)
                rw [hw_full, List.mem_append, List.mem_append, List.mem_cons] at hr_wp
                rcases hr_wp with (hr1 | hr_eq) | hr2
                · rcases List.append_of_mem hr1 with ⟨a₁, a₂, hva⟩
                  have hrz : Precedes p r z :=
                    Or.inr ⟨w_p, hw_p, a₁, a₂, v₂ ++ [x] ++ u₂ ++ [y] ++ u₃,
                      by simp [hw_full, hva, List.append_assoc]⟩
                  exact precedes_antisymm_of_isRare (mem_rareLetters.mp hr) hrz hzr
                · rcases hr_eq with rfl | h_nil
                  · rfl
                  · cases h_nil
                · rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append,
                    List.mem_cons, List.mem_cons] at hr2
                  rcases hr2 with (((h1 | h2) | h3) | h4) | h5
                  · exact (hv2_no r h1 hr).elim
                  · rcases h2 with rfl | h_nil
                    · exact (hx_r hr).elim
                    · cases h_nil
                  · exact (hu2_rare ⟨r, h3, hr⟩).elim
                  · rcases h4 with rfl | h_nil
                    · exact (hy_r hr).elim
                    · cases h_nil
                  · exact (hu3_rare ⟨r, h5, hr⟩).elim
              have hz_rq : z ∈ rareLetters q := hrare ▸ hz_rp
              have hzx_q :=
                precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hx_nrq hx_q hzx_p
              have hzy_q :=
                precedes_from_rare_of_not_rare_of_isChain h hchain_q hdeg_q hz_rq hy_nrq hy_q hzy_p
              have hzx_ne : z ≠ x := fun h_eq ↦ hx_nrq (h_eq ▸ hz_rq)
              have hzy_ne : z ≠ y := fun h_eq ↦ hy_nrq (h_eq ▸ hz_rq)
              rcases hzx_q with rfl | ⟨wx, hwx, w₁, w₂, w₃, hwx_eq⟩
              · exact (hzx_ne rfl).elim
              · rcases hzy_q with rfl | ⟨wy, hwy, s₁, s₂, s₃, hwy_eq⟩
                · exact (hzy_ne rfl).elim
                · have hwx_no : ∀ r ∈ w₂ ++ [x] ++ w₃, ¬ IsRare q r := by
                    intro r hr hrr
                    have hr_rq : r ∈ rareLetters q := mem_rareLetters.mpr hrr
                    have hr_rp : r ∈ rareLetters p := hrare ▸ hr_rq
                    have hzr_q : Precedes q z r := by
                      rw [List.mem_append, List.mem_append, List.mem_cons] at hr
                      rcases hr with (hr1 | hr_eq) | hr2
                      · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hw2⟩
                        exact Or.inr ⟨wx, hwx, w₁, t₁, t₂ ++ [x] ++ w₃,
                          by simp [hwx_eq, hw2, List.append_assoc]⟩
                      · rcases hr_eq with rfl | h_nil
                        · exact Or.inr ⟨wx, hwx, w₁, w₂, w₃, by simp [hwx_eq]⟩
                        · cases h_nil
                      · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hw3⟩
                        exact Or.inr ⟨wx, hwx, w₁, w₂ ++ [x] ++ t₁, t₂,
                          by simp [hwx_eq, hw3, List.append_assoc]⟩
                    have hzr_p := precedes_rare_of_satisfies_brandtB0 h.symm hz_rq hr_rq hzr_q
                    have hzr_eq := hz_max r hr_rp hzr_p
                    subst hzr_eq
                    rw [List.mem_append, List.mem_append, List.mem_cons] at hr
                    rcases hr with (hr1 | hr_eq) | hr2
                    · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hw2⟩
                      exact hrr.2 wx hwx ⟨w₁, t₁, t₂ ++ [x] ++ w₃,
                        by simp [hwx_eq, hw2, List.append_assoc]⟩
                    · rcases hr_eq with rfl | h_nil
                      · exact hzx_ne rfl
                      · cases h_nil
                    · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hw3⟩
                      exact hrr.2 wx hwx ⟨w₁, w₂ ++ [x] ++ t₁, t₂,
                        by simp [hwx_eq, hw3, List.append_assoc]⟩
                  have hwy_no : ∀ r ∈ s₂ ++ [y] ++ s₃, ¬ IsRare q r := by
                    intro r hr hrr
                    have hr_rq : r ∈ rareLetters q := mem_rareLetters.mpr hrr
                    have hr_rp : r ∈ rareLetters p := hrare ▸ hr_rq
                    have hzr_q : Precedes q z r := by
                      rw [List.mem_append, List.mem_append, List.mem_cons] at hr
                      rcases hr with (hr1 | hr_eq) | hr2
                      · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hs2⟩
                        exact Or.inr ⟨wy, hwy, s₁, t₁, t₂ ++ [y] ++ s₃,
                          by simp [hwy_eq, hs2, List.append_assoc]⟩
                      · rcases hr_eq with rfl | h_nil
                        · exact Or.inr ⟨wy, hwy, s₁, s₂, s₃, by simp [hwy_eq]⟩
                        · cases h_nil
                      · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hs3⟩
                        exact Or.inr ⟨wy, hwy, s₁, s₂ ++ [y] ++ t₁, t₂,
                          by simp [hwy_eq, hs3, List.append_assoc]⟩
                    have hzr_p := precedes_rare_of_satisfies_brandtB0 h.symm hz_rq hr_rq hzr_q
                    have hzr_eq := hz_max r hr_rp hzr_p
                    subst hzr_eq
                    rw [List.mem_append, List.mem_append, List.mem_cons] at hr
                    rcases hr with (hr1 | hr_eq) | hr2
                    · rcases List.append_of_mem hr1 with ⟨t₁, t₂, hs2⟩
                      exact hrr.2 wy hwy ⟨s₁, t₁, t₂ ++ [y] ++ s₃,
                        by simp [hwy_eq, hs2, List.append_assoc]⟩
                    · rcases hr_eq with rfl | h_nil
                      · exact hzy_ne rfl
                      · cases h_nil
                    · rcases List.append_of_mem hr2 with ⟨t₁, t₂, hs3⟩
                      exact hrr.2 wy hwy ⟨s₁, s₂ ++ [y] ++ t₁, t₂,
                        by simp [hwy_eq, hs3, List.append_assoc]⟩
                  have hwx_sq := squaring_lemma (w₁ ++ [z]) (w₂ ++ [x] ++ w₃) []
                    (by simp) (by simp)
                    (by have heq : FreeSemigroup.ofList ((w₁ ++ [z]) ++ (w₂ ++ [x] ++ w₃) ++ [])
                          (by simp) = wx :=
                          FreeSemigroup.toList_injective (by simp [hwx_eq, List.append_assoc])
                        rw [heq]; exact hwx)
                    hwx_no
                  have hwy_sq := squaring_lemma (s₁ ++ [z]) (s₂ ++ [y] ++ s₃) []
                    (by simp) (by simp)
                    (by have heq : FreeSemigroup.ofList ((s₁ ++ [z]) ++ (s₂ ++ [y] ++ s₃) ++ [])
                          (by simp) = wy :=
                          FreeSemigroup.toList_injective (by simp [hwy_eq, List.append_assoc])
                        rw [heq]; exact hwy)
                    hwy_no
                  have hwx_zx2 : SigmaLe q
                      (FreeSemigroup.ofList ((w₁ ++ [z]) ++ [x, x]) (by simp)).toTerm := by
                    have h1 : SigmaLe q (FreeSemigroup.ofList ((w₁ ++ [z]) ++
                        (sqList w₂ ++ [x, x] ++ sqList w₃)) (by simp)).toTerm := by
                      have heq :
                          FreeSemigroup.ofList ((w₁ ++ [z]) ++ sqList (w₂ ++ [x] ++ w₃) ++ [])
                            (by simp) = FreeSemigroup.ofList ((w₁ ++ [z]) ++
                          (sqList w₂ ++ [x, x] ++ sqList w₃)) (by simp) :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      rwa [heq] at hwx_sq
                    have h2 :=
                      sigmaLe_sqList_suffix ((w₁ ++ [z]) ++ (sqList w₂ ++ [x, x])) w₃ (by simp)
                    have h3 := sigmaLe_sqList_infix (w₁ ++ [z]) w₂ [x, x] (by simp) (by simp)
                    have heq1 :
                        FreeSemigroup.ofList ((w₁ ++ [z]) ++ (sqList w₂ ++ [x, x] ++ sqList w₃))
                          (by simp) =
                        FreeSemigroup.ofList (((w₁ ++ [z]) ++ (sqList w₂ ++ [x, x])) ++
                          sqList w₃) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    have heq2 : FreeSemigroup.ofList ((w₁ ++ [z]) ++ (sqList w₂ ++ [x, x]))
                        (by simp) =
                        FreeSemigroup.ofList ((w₁ ++ [z]) ++ sqList w₂ ++ [x, x]) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    exact sigmaLe_trans h1 (sigmaLe_trans (heq1 ▸ h2) (heq2 ▸ h3))
                  have hwy_zy2 : SigmaLe q
                      (FreeSemigroup.ofList ((s₁ ++ [z]) ++ [y, y]) (by simp)).toTerm := by
                    have h1 : SigmaLe q (FreeSemigroup.ofList ((s₁ ++ [z]) ++
                        (sqList s₂ ++ [y, y] ++ sqList s₃)) (by simp)).toTerm := by
                      have heq :
                          FreeSemigroup.ofList ((s₁ ++ [z]) ++ sqList (s₂ ++ [y] ++ s₃) ++ [])
                            (by simp) = FreeSemigroup.ofList ((s₁ ++ [z]) ++
                          (sqList s₂ ++ [y, y] ++ sqList s₃)) (by simp) :=
                        FreeSemigroup.toList_injective (by simp [List.append_assoc])
                      rwa [heq] at hwy_sq
                    have h2 :=
                      sigmaLe_sqList_suffix ((s₁ ++ [z]) ++ (sqList s₂ ++ [y, y])) s₃ (by simp)
                    have h3 := sigmaLe_sqList_infix (s₁ ++ [z]) s₂ [y, y] (by simp) (by simp)
                    have heq1 :
                        FreeSemigroup.ofList ((s₁ ++ [z]) ++ (sqList s₂ ++ [y, y] ++ sqList s₃))
                          (by simp) =
                        FreeSemigroup.ofList (((s₁ ++ [z]) ++ (sqList s₂ ++ [y, y])) ++
                          sqList s₃) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    have heq2 : FreeSemigroup.ofList ((s₁ ++ [z]) ++ (sqList s₂ ++ [y, y]))
                        (by simp) =
                        FreeSemigroup.ofList ((s₁ ++ [z]) ++ sqList s₂ ++ [y, y]) (by simp) :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    exact sigmaLe_trans h1 (sigmaLe_trans (heq1 ▸ h2) (heq2 ▸ h3))
                  have hcross := sigmaLe_crossing_list w₁ (FreeSemigroup.of z) [x, x] s₁ [y, y]
                  have hw_w1zy2 : SigmaLe q
                      (FreeSemigroup.wrapList w₁ (FreeSemigroup.of z) [y, y]).toTerm := by
                    have heq1 : FreeSemigroup.ofList ((w₁ ++ [z]) ++ [x, x]) (by simp) =
                        FreeSemigroup.wrapList w₁ (FreeSemigroup.of z) [x, x] :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    have heq2 : FreeSemigroup.ofList ((s₁ ++ [z]) ++ [y, y]) (by simp) =
                        FreeSemigroup.wrapList s₁ (FreeSemigroup.of z) [y, y] :=
                      FreeSemigroup.toList_injective (by simp [List.append_assoc])
                    exact sigmaLe_trans
                      (sigmaLe_add_of_sigmaLe (heq1 ▸ hwx_zx2) (heq2 ▸ hwy_zy2)) hcross
                  let w1z : FreeSemigroup α := FreeSemigroup.wrapList w₁ (FreeSemigroup.of z) []
                  have hw1z_x2 : FreeSemigroup.ofList ((w₁ ++ [z]) ++ [x, x]) (by simp) =
                      w1z * (FreeSemigroup.of x * FreeSemigroup.of x) :=
                    FreeSemigroup.toList_injective (by simp [w1z, List.append_assoc])
                  have hw1z_y2 : FreeSemigroup.wrapList w₁ (FreeSemigroup.of z) [y, y] =
                      w1z * (FreeSemigroup.of y * FreeSemigroup.of y) :=
                    FreeSemigroup.toList_injective (by simp [w1z, List.append_assoc])
                  let big : FreeSemigroup α :=
                    w1z * (((FreeSemigroup.of x * FreeSemigroup.of x) *
                      (FreeSemigroup.of x * FreeSemigroup.of x)) *
                      (FreeSemigroup.of y * FreeSemigroup.of y))
                  have hbig : SigmaLe q big.toTerm :=
                    sigmaLe_combine_Px2_Py2_into_Px4y2 w1z x y
                      (hw1z_x2 ▸ hwx_zx2) (hw1z_y2 ▸ hw_w1zy2)
                  exact hnot (Or.inr ⟨big, hbig, ⟨w1z.toList, [x, x, x], [y],
                    by simp [big, List.append_assoc]⟩⟩)
          · -- Subcase 3.1: u₁ has no rare letters, so u₃ contains a rare letter (first z in u₃)
            have hex_u3 : ∃ r ∈ u₃, r ∈ rareLetters p := hu1_or_u3.resolve_left hu1_rare
            rcases exists_first_in_rare (rareLetters p) u₃ hex_u3 with
              ⟨v₁, z, v₂, hu3_eq, hz_rp, hv1_no⟩
            have hw_full : w_p.toList = (u₁ ++ [x] ++ u₂ ++ [y] ++ v₁) ++ [z] ++ v₂ := by
              simp [hw_eq, hu3_eq, List.append_assoc]
            have hxz_p : Precedes p x z :=
              Or.inr ⟨w_p, hw_p, u₁, u₂ ++ [y] ++ v₁, v₂, by simp [hw_full, List.append_assoc]⟩
            have hyz_p : Precedes p y z :=
              Or.inr ⟨w_p, hw_p, u₁ ++ [x] ++ u₂, v₁, v₂, by simp [hw_full, List.append_assoc]⟩
            have hz_min : ∀ r ∈ rareLetters p, Precedes p r z → r = z := by
              intro r hr hrz
              have hr_wp : r ∈ w_p.toList := FreeSemigroup.mem_vars.mp
                (rareLetters_subset_vars_of_isChain hchain_p hw_p hr)
              rw [hw_full, List.mem_append, List.mem_append, List.mem_cons] at hr_wp
              rcases hr_wp with (hr1 | hr_eq) | hr2
              · rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append,
                  List.mem_cons, List.mem_cons] at hr1
                rcases hr1 with (((h1 | h2) | h3) | h4) | h5
                · exact (hu1_rare ⟨r, h1, hr⟩).elim
                · rcases h2 with rfl | h_nil
                  · exact (hx_r hr).elim
                  · cases h_nil
                · exact (hu2_rare ⟨r, h3, hr⟩).elim
                · rcases h4 with rfl | h_nil
                  · exact (hy_r hr).elim
                  · cases h_nil
                · exact (hv1_no r h5 hr).elim
              · rcases hr_eq with rfl | h_nil
                · rfl
                · cases h_nil
              · rcases List.append_of_mem hr2 with ⟨a₁, a₂, hva⟩
                have hzr : Precedes p z r :=
                  Or.inr ⟨w_p, hw_p, u₁ ++ [x] ++ u₂ ++ [y] ++ v₁, a₁, a₂,
                    by simp [hw_full, hva, List.append_assoc]⟩
                exact precedes_antisymm_of_isRare (mem_rareLetters.mp hr) hrz hzr
            exact hnot (h_min_combine z hz_rp hz_min hxz_p hyz_p)

/-- **Lemma 6(3) (Chain Rare-Letter Poset Case)** (`\label{isomorphism}`): If $B_0$ satisfies
$\mathbf{p} \approx \mathbf{q}$ and $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$
is a chain, then the relations $\xrightarrow{\mathbf{p}}$ and $\xrightarrow{\mathbf{q}}$
coincide. -/
theorem precedes_eq_of_satisfies_brandtB0_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_p : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) :
    Precedes p = Precedes q := by
  have hchain_q := isChain_rarePoset_of_satisfies_brandtB0 h hchain_p
  funext x y
  exact propext
    ⟨precedes_imp_of_satisfies_brandtB0_of_isChain h hchain_p,
     precedes_imp_of_satisfies_brandtB0_of_isChain h.symm hchain_q⟩

/-- **Lemma 6 (Chain Rare-Letter Poset Case)** (`\label{isomorphism}`): If $B_0$ satisfies an
identity $\mathbf{p} \approx \mathbf{q}$ whose rare-letter poset is a chain, then
$c(\mathbf{p}) = c(\mathbf{q})$, $R(\mathbf{p}) = R(\mathbf{q})$, and
${\xrightarrow{\mathbf{p}}} = {\xrightarrow{\mathbf{q}}}$. -/
theorem lemma6_invariants_of_satisfies_brandtB0_of_isChain [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SatisfiesEquation BrandtB0 p q)
    (hchain_p : IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) :
    p.varFinset = q.varFinset ∧ rareLetters p = rareLetters q ∧ Precedes p = Precedes q :=
  ⟨varFinset_eq_of_satisfies_brandtB0 h,
   rareLetters_eq_of_satisfies_brandtB0 h,
   precedes_eq_of_satisfies_brandtB0_of_isChain h hchain_p⟩

end PrecedenceInvariance

end Papers.arxiv_2305_17466
