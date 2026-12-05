module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.SmallExamples

/-!
# Hook-Degree Inclusion (Theorem 5.5)

This module formalizes Theorem 5.5 (`thm: inclusion`, `main.tex:473–502`) of Eugenio Giannelli and
Giada Volpato, *Sylow branching coefficients and hook partitions* (`arXiv:2301.07580v1`) under
standard Lean axioms:

- `eq_two_pow_of_mem_irr_sylowTwoPowGroup`: every irreducible character of `sylowTwoPowGroup t`
  has degree `2 ^ j` for some `j ≤ alphaTwoPow t`.
- `hookDegreeSet_twoPow_step`: for every $t \ge 2$ and $k \ge 1$,
  $\mathcal{H}_{2^t}^k \subseteq \mathcal{H}_{2^t}^{k - 1}$.
- `hookDegreeSet_antitone`: for every $n \in \mathbb{N}$, every Sylow $2$-subgroup $P$ of
  $\mathfrak{S}_n$, and all $l \le k$, $\mathcal{H}_n^k \subseteq \mathcal{H}_n^l$.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2301.07580v1`), Section 5,
lines 473–502. No source discrepancies affect the statements proved here.
-/

@[expose] public section

open Finset
open TauCeti (spechtModuleℂ littlewoodRichardsonCoeff irreducibleCharacters irreducibleConstituents)
open scoped BigOperators

namespace Papers.arxiv_2301_07580

private theorem two_pow_succ_eq_add' (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ, mul_two]

private theorem eq_of_two_pow_cast_eq {a b : ℕ} (h : (2 ^ a : ℂ) = (2 ^ b : ℂ)) : a = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective (R := ℂ) (by simpa using h))

private theorem exists_le_sum_eq' :
    ∀ {r : ℕ} (b : Fin r → ℕ) {j : ℕ}, j ≤ ∑ i, b i →
      ∃ c : Fin r → ℕ, (∀ i, c i ≤ b i) ∧ ∑ i, c i = j
  | 0, _, j, hj => ⟨Fin.elim0, fun i ↦ i.elim0, by simp at hj ⊢; omega⟩
  | r + 1, b, j, hj => by
      rw [Fin.sum_univ_succ] at hj
      obtain ⟨c', hc'le, hc'sum⟩ :=
        exists_le_sum_eq' (fun i : Fin r ↦ b i.succ) (show j - min j (b 0) ≤ _ by omega)
      refine ⟨Fin.cons (min j (b 0)) c', fun i ↦ Fin.cases (min_le_right j (b 0)) hc'le i, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hc'sum]; omega

/-- Every irreducible character of `sylowTwoPowGroup t` has degree `2 ^ j` for some
`j ≤ alphaTwoPow t`. -/
theorem eq_two_pow_of_mem_irr_sylowTwoPowGroup {t : ℕ} {ψ : sylowTwoPowGroup t → ℂ}
    (hψ : ψ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup t)) :
    ∃ j ≤ alphaTwoPow t, ψ 1 = (2 ^ j : ℂ) := by
  obtain ⟨d, _, hd⟩ := exists_pos_degree_of_mem_irreducibleCharacters hψ
  have hmem : d ∈ characterDegrees (sylowTwoPowGroup t) := ⟨ψ, hψ, hd⟩
  rw [characterDegrees_sylowTwoPowGroup_eq t] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem; exact ⟨j, hj, by simpa using hd⟩

private theorem hookDegreeSet_twoPow_step_aux :
    ∀ (t : ℕ), 2 ≤ t → ∀ {k : ℕ}, 1 ≤ k →
      hookDegreeSet (sylowTwoPow t) k ⊆ hookDegreeSet (sylowTwoPow t) (k - 1)
  | 0, ht, _, _ => absurd ht (by omega)
  | 1, ht, _, _ => absurd ht (by omega)
  | 2, _, k, hk => by
      intro lam hlam
      let _ : Fintype (sylowTwoPow 2).toSubgroup := Fintype.ofFinite _
      obtain ⟨hhook, φ, hφconst, hφdeg⟩ := (mem_hookDegreeSet_iff (sylowTwoPow 2)).mp hlam
      have hcd : 2 ^ k ∈ characterDegrees (sylowTwoPow 2) :=
        ⟨φ, TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφconst,
          by simpa using hφdeg⟩
      rw [characterDegrees_sylowTwo_eq (2 ^ 2) (sylowTwoPow 2), alphaNat_twoPow,
        alphaTwoPow_two] at hcd
      obtain ⟨j, hj, hpow⟩ := hcd
      have hj1 : j = 1 := by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · have := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk); omega
        · rfl
      have hk1 : k = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) (hj1 ▸ hpow)
      subst hk1
      rw [show 1 - 1 = 0 from rfl, hookDegreeSet_zero (by decide), hookBox_self]; exact hhook
  | s + 3, _, k, hk => by
      have ih : ∀ {k}, 1 ≤ k →
          hookDegreeSet (sylowTwoPow (s + 2)) k ⊆ hookDegreeSet (sylowTwoPow (s + 2)) (k - 1) :=
        fun {_} hk' ↦ hookDegreeSet_twoPow_step_aux (s + 2) (by omega) hk'
      have hpow : 2 ^ (s + 3) = 2 ^ (s + 2) + 2 ^ (s + 2) := two_pow_succ_eq_add' (s + 2)
      let _ : Fintype (sylowTwoPowSubgroup (s + 2)) := Fintype.ofFinite _
      let _ : Fintype (sylowTwoPowSubgroup (s + 3)) := Fintype.ofFinite _
      intro lam hlam
      have hhook : lam ∈ hookPartitions (2 ^ (s + 3)) := hlam.1
      obtain ⟨θ, hθconst, hθdeg⟩ := mem_hookDegreeSet_sylowTwoPow_exists hlam
      have hirr_of : ∀ {m : ℕ} [Fintype (sylowTwoPowSubgroup m)] {μ : (2 ^ m).Partition}
          {ψ : sylowTwoPowGroup m → ℂ},
          (ψ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ)).character →
          ψ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) := fun {m} _ {μ} {ψ} h ↦ by
        have hi := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv m)
          (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ h)
        rwa [show (ψ ∘ (sylowTwoPowMulEquiv m).symm) ∘ sylowTwoPowMulEquiv m = ψ from
          funext fun w ↦ by simp] at hi
      have hθ' : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup (s + 2))
          (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hirr_of hθconst
      have mk_ind : ∀ {μ₁ μ₂ : (2 ^ (s + 2)).Partition}
          {ψ₁ ψ₂ : sylowTwoPowGroup (s + 2) → ℂ} {e₁ e₂ : ℕ},
          littlewoodRichardsonCoeff μ₁ μ₂ (Equiv.cast (congrArg Nat.Partition hpow) lam) ≠ 0 →
          (ψ₁ ∘ (sylowTwoPowMulEquiv (s + 2)).symm) ∈ irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup (s + 2)).resFDRep (spechtModuleℂ μ₁)).character →
          (ψ₂ ∘ (sylowTwoPowMulEquiv (s + 2)).symm) ∈ irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup (s + 2)).resFDRep (spechtModuleℂ μ₂)).character →
          ψ₁ ≠ ψ₂ → ψ₁ 1 = (2 ^ e₁ : ℂ) → ψ₂ 1 = (2 ^ e₂ : ℂ) → e₁ + e₂ + 1 = k - 1 →
          lam ∈ hookDegreeSet (sylowTwoPow (s + 3)) (k - 1) := by
        intro μ₁ μ₂ ψ₁ ψ₂ e₁ e₂ hlr h1 h2 hne hd1 hd2 hsum
        refine mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hhook, _,
          (wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff lam (hirr_of h1)
            (hirr_of h2) hne).mpr ⟨μ₁, μ₂, hlr, h1, h2⟩, ?_⟩
        change wreathIndChar (G := sylowTwoPowGroup (s + 2)) ψ₁ ψ₂
          ((sylowTwoPowMulEquiv (s + 3)).symm 1) = (2 ^ (k - 1) : ℂ)
        rw [map_one, wreathIndChar_twoPow_apply_one (n := s + 2) rfl, hd1, hd2, ← hsum,
          pow_succ, pow_add]; ring
      rcases (mem_irreducibleCharacters_cyclicWreath_two_iff
          (G := sylowTwoPowGroup (s + 2))).mp hθ' with
        ⟨ψ, hψ, α, hα, heq⟩ | ⟨θ₁, hθ₁, θ₂, hθ₂, hne, heq⟩
      · obtain ⟨m, _, hm⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hψ
        have hk2m : k = 2 * m := by
          rw [wreathExtendChar_twoPow_apply_one hα heq, hm, ← pow_mul'] at hθdeg
          exact (eq_of_two_pow_cast_eq (by simpa [mul_comm] using hθdeg)).symm
        by_cases hm2 : 2 ≤ m
        · obtain ⟨μ, hμ, ν, _, hlr, hcμ, hcν⟩ :=
            exists_hook_lr_of_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow hhook hψ hα
              (by rwa [← heq])
          have hμm2 : μ ∈ hookDegreeSet (sylowTwoPow (s + 2)) (m - 2) := by
            have h1 := ih (k := m) (by omega)
              (mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hμ, _, hcμ, by simpa using hm⟩)
            have h2 := ih (k := m - 1) (by omega) h1
            rwa [show m - 1 - 1 = m - 2 by omega] at h2
          obtain ⟨ψ', hψ'const, hψ'deg⟩ := mem_hookDegreeSet_sylowTwoPow_exists hμm2
          have hψne : ψ' ≠ ψ := fun h ↦ by
            have := eq_of_two_pow_cast_eq (hψ'deg.symm.trans ((congrFun h 1).trans hm)); omega
          exact mk_ind hlr hψ'const hcν hψne hψ'deg hm (by omega)
        · have hk2 : k = 2 := by omega
          subst hk2; rw [show 2 - 1 = 1 from rfl, hookDegreeSet_twoPow_one (by omega)]
          exact hookDegreeSet_subset_hookBox_sub_one Nat.one_le_two_pow (by omega) _ hlam
      · obtain ⟨h₁, _, hh₁⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hθ₁
        obtain ⟨h₂, _, hh₂⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hθ₂
        have hk_sum : h₁ + h₂ + 1 = k := by
          rw [wreathIndChar_twoPow_apply_one heq, hh₁, hh₂] at hθdeg
          exact (eq_of_two_pow_cast_eq (by rw [pow_succ, pow_add, ← hθdeg]; ring)).symm
        obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, hc₁, hc₂⟩ :=
          (wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff hhook hθ₁ hθ₂ hne).mp
            (by rwa [← heq])
        have wlog_step : ∀ {a₁ a₂ : ℕ} {ν₁ ν₂ : (2 ^ (s + 2)).Partition}
            {φ₁ φ₂ : sylowTwoPowGroup (s + 2) → ℂ},
            a₂ ≤ a₁ → a₁ + a₂ + 1 = k →
            ν₁ ∈ hookPartitions (2 ^ (s + 2)) → ν₂ ∈ hookPartitions (2 ^ (s + 2)) →
            littlewoodRichardsonCoeff ν₁ ν₂ (Equiv.cast (congrArg Nat.Partition hpow) lam) ≠ 0 →
            (φ₁ ∘ (sylowTwoPowMulEquiv (s + 2)).symm) ∈ irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup (s + 2)).resFDRep (spechtModuleℂ ν₁)).character →
            (φ₂ ∘ (sylowTwoPowMulEquiv (s + 2)).symm) ∈ irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup (s + 2)).resFDRep (spechtModuleℂ ν₂)).character →
            φ₁ 1 = (2 ^ a₁ : ℂ) → φ₂ 1 = (2 ^ a₂ : ℂ) →
            lam ∈ hookDegreeSet (sylowTwoPow (s + 3)) (k - 1) := by
          intro a₁ a₂ ν₁ ν₂ φ₁ φ₂ hle hsum hν₁ hν₂ hlr' hc₁' hc₂' hd₁ hd₂
          by_cases ha₁0 : a₁ = 0
          · rw [show k = 1 by omega, show 1 - 1 = 0 from rfl,
              hookDegreeSet_zero Nat.one_le_two_pow, hookBox_self]; exact hhook
          · obtain ⟨ψ, hψconst, hψdeg⟩ := mem_hookDegreeSet_sylowTwoPow_exists <|
              ih (k := a₁) (by omega)
                (mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hν₁, _, hc₁', by simpa using hd₁⟩)
            by_cases hψne : ψ ≠ φ₂
            · exact mk_ind hlr' hψconst hc₂' hψne hψdeg hd₂ (by omega)
            · push Not at hψne
              have ha₂eq : a₂ = a₁ - 1 :=
                (eq_of_two_pow_cast_eq (hψdeg.symm.trans ((congrFun hψne 1).trans hd₂))).symm
              by_cases ha₂0 : a₂ = 0
              · rw [show k = 2 by omega, show 2 - 1 = 1 from rfl,
                  hookDegreeSet_twoPow_one (by omega)]
                exact hookDegreeSet_subset_hookBox_sub_one Nat.one_le_two_pow (by omega) _ hlam
              · obtain ⟨ψ', hψ'const, hψ'deg⟩ := mem_hookDegreeSet_sylowTwoPow_exists <|
                  ih (k := a₂) (by omega)
                    (mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hν₂, _, hc₂', by simpa using hd₂⟩)
                have hne' : φ₁ ≠ ψ' := fun h ↦ by
                  have := eq_of_two_pow_cast_eq (hd₁.symm.trans ((congrFun h 1).trans hψ'deg))
                  omega
                exact mk_ind hlr' hc₁' hψ'const hne' hd₁ hψ'deg (by omega)
        rcases le_total h₂ h₁ with hle | hle
        · exact wlog_step hle hk_sum hμ₁ hμ₂ hlr hc₁ hc₂ hh₁ hh₂
        · have hlr_swap : littlewoodRichardsonCoeff μ₂ μ₁
              (Equiv.cast (congrArg Nat.Partition hpow) lam) ≠ 0 := by
            have hcomm := littlewoodRichardsonCoeff_comm μ₁ μ₂
              (Equiv.cast (congrArg Nat.Partition hpow) lam)
            rw [show Equiv.cast (congrArg Nat.Partition (add_comm (2 ^ (s + 2)) (2 ^ (s + 2))))
              (Equiv.cast (congrArg Nat.Partition hpow) lam) =
              Equiv.cast (congrArg Nat.Partition hpow) lam from rfl] at hcomm
            rwa [← hcomm]
          exact wlog_step hle (by omega) hμ₂ hμ₁ hlr_swap hc₂ hc₁ hh₂ hh₁

/-- Step inclusion for $2$-powers (`main.tex:482–498`): for every $t \ge 2$ and $k \ge 1$,
$\mathcal{H}_{2^t}^k \subseteq \mathcal{H}_{2^t}^{k - 1}$. -/
theorem hookDegreeSet_twoPow_step {t : ℕ} (ht : 2 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    hookDegreeSet (sylowTwoPow t) k ⊆ hookDegreeSet (sylowTwoPow t) (k - 1) :=
  hookDegreeSet_twoPow_step_aux t ht hk

private theorem hookDegreeSet_twoPow_antitone (t : ℕ) {l k : ℕ} (hlk : l ≤ k) :
    hookDegreeSet (sylowTwoPow t) k ⊆ hookDegreeSet (sylowTwoPow t) l := by
  by_cases ht : 2 ≤ t
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk; clear hlk
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hookDegreeSet_twoPow_step_aux t ht (k := l + d + 1) (by omega)
      exact Set.Subset.trans (by simpa [Nat.add_assoc] using hstep) ih
  · rcases (by omega : l = k ∨ 1 ≤ k) with rfl | hk
    · exact Set.Subset.rfl
    · intro lam hlam
      let _ : Fintype (sylowTwoPow t).toSubgroup := Fintype.ofFinite _
      obtain ⟨_, φ, hφconst, hφdeg⟩ := (mem_hookDegreeSet_iff (sylowTwoPow t)).mp hlam
      have hcd : 2 ^ k ∈ characterDegrees (sylowTwoPow t) :=
        ⟨φ, TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφconst,
          by simpa using hφdeg⟩
      rw [characterDegrees_sylowTwo_eq (2 ^ t), alphaNat_twoPow] at hcd
      obtain ⟨j, hj, hpow⟩ := hcd
      have hα0 : alphaTwoPow t = 0 := by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rfl
      have hj0 : j = 0 := by omega
      subst hj0
      have := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk); omega

/-- **Theorem 5.5** (`thm: inclusion`, `main.tex:473–502`): for every $n \in \mathbb{N}$, every
Sylow $2$-subgroup $P$ of $\mathfrak{S}_n$, and all $l \le k$,
$\mathcal{H}_n^k \subseteq \mathcal{H}_n^l$ (generalizing the source's range $n \ge 1$ and
$k \le \alpha_n$). -/
theorem hookDegreeSet_antitone {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) {l k : ℕ}
    (hlk : l ≤ k) : hookDegreeSet P k ⊆ hookDegreeSet P l := by
  rw [hookDegreeSet_eq P (binarySylow n) k, hookDegreeSet_eq P (binarySylow n) l]
  let _ : Fintype (binarySylowSubgroup n) := Fintype.ofFinite _
  let _ : ∀ i : Fin (binaryExponents n).length,
      Fintype (sylowTwoPowSubgroup ((binaryExponents n).get i)) := fun _ ↦ Fintype.ofFinite _
  intro lam hlam
  obtain ⟨hhook, φ', hφ'const, hφ'deg⟩ := mem_hookDegreeSet_binarySylow_iff.mp hlam
  obtain ⟨φ, hφirr, hφeq⟩ := mem_irreducibleCharacters_binarySylowGroup_iff.mp <|
    comp_mem_irreducibleCharacters_of_mulEquiv (binarySylowMulEquiv n)
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφ'const)
  have hφprod : ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘ (binarySylowMulEquiv n).symm) =
      φ' := funext fun y ↦ by
    simpa using (congrFun hφeq ((binarySylowMulEquiv n).symm y)).symm
  obtain ⟨mu, hmu_hook, hlr, hmu_const⟩ :=
    (prodChar_mem_irreducibleConstituents_binarySylow_hook_iff hhook hφirr).mp
      (hφprod.symm ▸ hφ'const)
  choose j _ hj using fun i : Fin (binaryExponents n).length ↦
    eq_two_pow_of_mem_irr_sylowTwoPowGroup (hφirr i)
  have hsum_j : ∑ i : Fin (binaryExponents n).length, j i = k := by
    have h1 : (φ' ∘ binarySylowMulEquiv n) 1 = (2 ^ k : ℂ) := by simpa using hφ'deg
    rw [congrFun hφeq 1, Finset.prod_congr rfl fun i _ ↦ by change φ i 1 = _; exact hj i] at h1
    exact eq_of_two_pow_cast_eq (by rw [← Finset.prod_pow_eq_pow_sum]; simpa using h1)
  obtain ⟨d, hd_le, hd_sum⟩ := exists_le_sum_eq' j (hsum_j.symm ▸ hlk)
  choose ψ hψconst hψdeg using fun i : Fin (binaryExponents n).length ↦
    mem_hookDegreeSet_sylowTwoPow_exists <|
      hookDegreeSet_twoPow_antitone ((binaryExponents n).get i) (hd_le i)
        (mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hmu_hook i, _, hmu_const i, by simpa using hj i⟩)
  have hψirr : ∀ i : Fin (binaryExponents n).length,
      ψ i ∈ irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i)) := fun i ↦ by
    have h := comp_mem_irreducibleCharacters_of_mulEquiv
      (sylowTwoPowMulEquiv ((binaryExponents n).get i))
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ (hψconst i))
    rwa [show (ψ i ∘ (sylowTwoPowMulEquiv _).symm) ∘ sylowTwoPowMulEquiv _ = ψ i from
      funext fun w ↦ by simp] at h
  refine mem_hookDegreeSet_binarySylow_iff.mpr ⟨hhook, _,
    (prodChar_mem_irreducibleConstituents_binarySylow_iff lam hψirr).mpr ⟨mu, hlr, hψconst⟩, ?_⟩
  change ∏ i : Fin (binaryExponents n).length, ψ i (((binarySylowMulEquiv n).symm 1) i) =
    (2 ^ l : ℂ)
  rw [map_one, Finset.prod_congr rfl fun i _ ↦ by change ψ i 1 = _; exact hψdeg i]
  norm_cast; rw [Finset.prod_pow_eq_pow_sum, hd_sum]

end Papers.arxiv_2301_07580
