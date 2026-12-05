module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01442.CaseIICancellation

/-!
# Main Theorem: Optimality and Symmetrical ZCCS Property of the Constructed Code Set

This module completes the proof of Theorem 1 (`\label{thm5.1}`, lines 257–379) of Kumar, Majhi,
and Paul (`arXiv:2305.01442v1`, `accepted_isit_v1.tex`) and proves concrete non-vacuity:

1. **Zero-lag cross-correlation (`qaryCodeSetACCF_zero_of_ne`, Eqs. (24)–(26))**: for
   $t_1 \neq t_2$, $\mathbf{a}^{t_1}_\sigma - \mathbf{a}^{t_2}_\sigma$ is a nontrivial linear form
   in the independent coordinates $\{\pi_\beta(m_\beta)\} \cup \{m - \delta + \beta\}$, so
   $\mathcal{C}(A^{t_1}, A^{t_2})(0) = 0$.
2. **Code set injectivity (`constructedCodeSet_injective`)**: distinct indices
   $t_1 \neq t_2 \in \{0, \dots, p^{k+\delta} - 1\}$ produce distinct phase matrices
   `phaseCodeSet hq ... t₁ ≠ ... t₂`.
3. **Theorem 1 (`theorem1_constructedCodeSet_isSZCCS`,
   `theorem1_constructedCodeSet_isOptimalSZCCS`)**: for any prime $p$, $q > 0$ with $p \mid q$,
   $0 \le \delta < m$, $1 \le k \le m - \delta$, and any `PathPartition m δ k`,
   `constructedCodeSet` is an optimal symmetrical
   $(p^{k+\delta}, p^k, p^m, p^{m-\delta} - 1)$-ZCCS (`IsQarySZCCS` and `IsQaryOptimalSZCCS`).
4. **Non-vacuity witness (`contiguousPartition`, `theorem1_nonvacuous_witness`)**: explicit
   inhabitation of `PathPartition m δ k` for all $1 \le k \le m - \delta$, instantiated on
   $(p, q, m, \delta, k) = (3, 3, 3, 1, 1)$.

## Main declarations

* `Papers.arxiv_2305_01442.qaryCodeSetACCF_zero_of_ne`: $\tau = 0$ cross-correlation vanishing
  for $t_1 \neq t_2$ (Eqs. (24)–(26)).
* `Papers.arxiv_2305_01442.constructedCodeSet_injective`: injectivity of `phaseCodeSet` on
  `constructedCodeSet`.
* `Papers.arxiv_2305_01442.theorem1_constructedCodeSet_isSZCCS`,
  `Papers.arxiv_2305_01442.theorem1_constructedCodeSet_isOptimalSZCCS`: **Theorem 1** and its
  optimality (`K = p^(k+δ) = M * (N / (Z + 1))`).
* `Papers.arxiv_2305_01442.contiguousPartition`,
  `Papers.arxiv_2305_01442.theorem1_nonvacuous_witness`: concrete non-vacuity witness.

## Source correspondence

* `accepted_isit_v1.tex` (`arXiv:2305.01442v1`):
  - Theorem 1 (`\label{thm5.1}`, lines 257–379):
    `qaryCodeSetACCF_zero_of_ne`, `constructedCodeSet_injective`,
    `theorem1_constructedCodeSet_isSZCCS`, `theorem1_constructedCodeSet_isOptimalSZCCS`.
  - Non-vacuity witness: `contiguousPartition`, `theorem1_nonvacuous_witness`.

## Formalization Notes

* In Equation (24)–(26) (line 368), the paper writes $\mathbf{d} = (t_{11} \oplus t_{21})
  \boldsymbol{x}_{\pi_1(m_1)} \oplus \dots \oplus (t_{1k+\delta} \oplus t_{2k+\delta})
  \boldsymbol{x}_m$ with $\oplus$ (typo for subtraction $t_{1,\nu} - t_{2,\nu} \pmod p$,
  and $(t_{1k+1} \oplus t_{1k+1})$ typo for $(t_{1,k+1} - t_{2,k+1})$). Since $t_1 \neq t_2$,
  some digit satisfies $t_{1,\nu} \neq t_{2,\nu} \pmod p$, so the difference coefficient is
  non-zero in $\mathbb{Z}_p$ regardless of sign (`qaryCodeSetACCF_zero_of_ne`).
* For prime $p$, $0 < q$, and $p \mid q$, we automatically have $q \ge p \ge 2$, matching
  Definition 1's standing condition on $q$.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

section MainTheorem

/-- **Equations (24)–(26)**: For distinct code indices
$t_1 \neq t_2 \in \{0, \dots, p^{k+\delta}-1\}$, the zero-lag aperiodic cross-correlation
$\mathcal{C}(A^{t_1}, A^{t_2})(0)$ vanishes. -/
theorem qaryCodeSetACCF_zero_of_ne {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ ≤ m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    {t₁ t₂ : Fin (p ^ (k + δ))} (ht : t₁ ≠ t₂) :
    qaryCodeSetACCF hq (constructedCodeSet hp.pos hδm P lam lam0 t₁)
      (constructedCodeSet hp.pos hδm P lam lam0 t₂) 0 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [qaryCodeSetACCF_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [qaryACCF_eq_piecewise]
  have h0 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((p ^ m : ℕ) : ℤ) - 1 := by
    have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    omega
  rw [dite_eq_left h0]
  simp only [Int.toNat_zero, Nat.sub_zero, add_zero, Fin.eta]
  let idx : Fin (k + δ) → Fin m := fun u ↦
    if hu : u.1 < k then P.last ⟨u.1, hu⟩ else tailCoord hδm ⟨u.1 - k, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro u₁ u₂ heq
    dsimp only [idx] at heq
    by_cases h₁ : u₁.1 < k <;> by_cases h₂ : u₂.1 < k
    · rw [dite_eq_left h₁, dite_eq_left h₂] at heq
      have hβ := P.last_injective heq
      have hv := congrArg Fin.val hβ
      dsimp at hv
      exact Fin.ext hv
    · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
      exact absurd heq (P.last_ne_tailCoord hδm _ _)
    · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
      exact absurd heq.symm (P.last_ne_tailCoord hδm _ _)
    · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
      have hβ := tailCoord_injective hδm heq
      have hv := congrArg Fin.val hβ
      dsimp at hv
      exact Fin.ext (by omega)
  let c : Fin m → ZMod p := fun i ↦
    if h : ∃ u : Fin (k + δ), idx u = i then
      let u := Classical.choose h
      ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ u).1 : ZMod p) -
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ u).1 : ZMod p)
    else 0
  have hc_idx : ∀ u : Fin (k + δ),
      c (idx u) =
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ u).1 : ZMod p) -
          ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ u).1 : ZMod p) := by
    intro u
    have hex : ∃ u' : Fin (k + δ), idx u' = idx u := ⟨u, rfl⟩
    dsimp only [c]
    rw [dite_eq_left hex]
    have hu_eq : Classical.choose hex = u := hidx_inj (Classical.choose_spec hex)
    rw [hu_eq]
  have hc_non_idx : ∀ i : Fin m, (∀ u : Fin (k + δ), idx u ≠ i) → c i = 0 := by
    intro i hno
    dsimp only [c]
    exact dite_eq_right fun ⟨u, hu⟩ ↦ hno u hu
  have hc_exists : ∃ i₀ : Fin m, c i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht
    refine InformationTheory.eq_of_littleEndianDigit_eq hp.pos fun u ↦ ?_
    have hc0 := hall (idx u)
    rw [hc_idx u, sub_eq_zero] at hc0
    have hval := congrArg ZMod.val hc0
    rw [ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ u).2,
      ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ u).2] at hval
    exact Fin.ext hval
  have hdiff_r : ∀ r : Fin (p ^ m),
      constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
        constructedCodeSet hp.pos hδm P lam lam0 t₂ σ r =
      0 + ((q / p : ℕ) : ZMod q) *
        ∑ i : Fin m, ((c i).val : ZMod q) *
          ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q) := by
    intro r
    let x := InformationTheory.littleEndianDigit p m hp.pos r
    have hcode :
        constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ r =
        ((q / p : ℕ) : ZMod q) *
          ((∑ β : Fin k,
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨β.1, by omega⟩).1 : ZMod q)) *
                ((x (P.last β)).1 : ZMod q)) +
           (∑ β : Fin δ,
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨k + β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨k + β.1, by omega⟩).1 : ZMod q)) *
                ((x (tailCoord hδm β)).1 : ZMod q))) := by
      simp only [constructedCodeSet_apply, codeMVF_def]
      set A := ∑ β : Fin k,
        ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
          ((x (P.first β)).1 : ZMod q)
      set B₁ := ∑ β : Fin k,
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ ⟨β.1, by omega⟩).1 : ZMod q) *
          ((x (P.last β)).1 : ZMod q)
      set B₂ := ∑ β : Fin k,
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ ⟨β.1, by omega⟩).1 : ZMod q) *
          ((x (P.last β)).1 : ZMod q)
      set C₁ := ∑ β : Fin δ,
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
            ⟨k + β.1, by omega⟩).1 : ZMod q) *
          ((x (tailCoord hδm β)).1 : ZMod q)
      set C₂ := ∑ β : Fin δ,
        ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
            ⟨k + β.1, by omega⟩).1 : ZMod q) *
          ((x (tailCoord hδm β)).1 : ZMod q)
      have hring :
          (baseMVF P lam lam0 x + ((q / p : ℕ) : ZMod q) * (A + B₁ + C₁)) -
          (baseMVF P lam lam0 x + ((q / p : ℕ) : ZMod q) * (A + B₂ + C₂)) =
          ((q / p : ℕ) : ZMod q) * ((B₁ - B₂) + (C₁ - C₂)) := by ring
      rw [hring]
      dsimp only [B₁, B₂, C₁, C₂]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
    have hsum_idx :
        (∑ u : Fin (k + δ), ((c (idx u)).val : ZMod q) * ((x (idx u)).1 : ZMod q)) =
        (∑ β : Fin k, ((c (P.last β)).val : ZMod q) * ((x (P.last β)).1 : ZMod q)) +
        (∑ β : Fin δ,
          ((c (tailCoord hδm β)).val : ZMod q) * ((x (tailCoord hδm β)).1 : ZMod q)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hlt : (Fin.castAdd δ β).1 < k := β.2
        have hidx_eq : idx (Fin.castAdd δ β) = P.last β := by
          dsimp only [idx]; rw [dite_eq_left hlt]; rfl
        rw [hidx_eq]
      · refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hnlt : ¬ (Fin.natAdd k β).1 < k := by dsimp; omega
        have hidx_eq : idx (Fin.natAdd k β) = tailCoord hδm β := by
          dsimp only [idx]; rw [dite_eq_right hnlt]
          congr 1; ext; dsimp; omega
        rw [hidx_eq]
    have hsum_all :
        (∑ i : Fin m, ((c i).val : ZMod q) * ((x i).1 : ZMod q)) =
        ∑ u : Fin (k + δ), ((c (idx u)).val : ZMod q) * ((x (idx u)).1 : ZMod q) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun i : Fin m ↦ ∃ u : Fin (k + δ), idx u = i)
        (fun i : Fin m ↦ ((c i).val : ZMod q) * ((x i).1 : ZMod q))
      have hzero_out :
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ ∃ u : Fin (k + δ), idx u = i),
            ((c i).val : ZMod q) * ((x i).1 : ZMod q)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hno : ∀ u : Fin (k + δ), idx u ≠ i := by
          intro u hu
          exact (Finset.mem_filter.mp hi).2 ⟨u, hu⟩
        rw [hc_non_idx i hno, ZMod.val_zero, Nat.cast_zero, zero_mul]
      rw [← hsplit, hzero_out, add_zero]
      refine (Finset.sum_bij (s := Finset.univ)
        (t := Finset.univ.filter (fun i : Fin m ↦ ∃ u : Fin (k + δ), idx u = i))
        (fun u _ ↦ (idx u : Fin m))
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩)
        (fun u₁ _ u₂ _ h ↦ hidx_inj h)
        (fun i hi ↦ by
          obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨u, Finset.mem_univ u, hu⟩)
        (fun _ _ ↦ rfl)).symm
    have hscale1 :
        ((q / p : ℕ) : ZMod q) *
          (∑ β : Fin k,
            (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                ⟨β.1, by omega⟩).1 : ZMod q) -
              ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                ⟨β.1, by omega⟩).1 : ZMod q)) *
              ((x (P.last β)).1 : ZMod q)) =
        ((q / p : ℕ) : ZMod q) *
          (∑ β : Fin k, ((c (P.last β)).val : ZMod q) * ((x (P.last β)).1 : ZMod q)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hidx_eq : idx ⟨β.1, by omega⟩ = P.last β := by
        dsimp only [idx]; rw [dite_eq_left β.2]
      have hcβ := hc_idx ⟨β.1, by omega⟩
      rw [hidx_eq] at hcβ
      have hsub := mul_div_mul_sub_eq hp.pos hpq
        (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ ⟨β.1, by omega⟩).1
        (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ ⟨β.1, by omega⟩).1
        (c (P.last β)) hcβ.symm
      calc ((q / p : ℕ) : ZMod q) *
            ((((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                ⟨β.1, by omega⟩).1 : ZMod q) -
              ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                ⟨β.1, by omega⟩).1 : ZMod q)) *
              ((x (P.last β)).1 : ZMod q))
          = (((q / p : ℕ) : ZMod q) *
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨β.1, by omega⟩).1 : ZMod q))) *
              ((x (P.last β)).1 : ZMod q) := by ring
        _ = (((q / p : ℕ) : ZMod q) * ((c (P.last β)).val : ZMod q)) *
              ((x (P.last β)).1 : ZMod q) := by rw [hsub]
        _ = ((q / p : ℕ) : ZMod q) *
              (((c (P.last β)).val : ZMod q) * ((x (P.last β)).1 : ZMod q)) := by ring
    have hscale2 :
        ((q / p : ℕ) : ZMod q) *
          (∑ β : Fin δ,
            (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                ⟨k + β.1, by omega⟩).1 : ZMod q) -
              ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                ⟨k + β.1, by omega⟩).1 : ZMod q)) *
              ((x (tailCoord hδm β)).1 : ZMod q)) =
        ((q / p : ℕ) : ZMod q) *
          (∑ β : Fin δ,
            ((c (tailCoord hδm β)).val : ZMod q) * ((x (tailCoord hδm β)).1 : ZMod q)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hnlt : ¬ (k + β.1) < k := by omega
      have hidx_eq : idx ⟨k + β.1, by omega⟩ = tailCoord hδm β := by
        dsimp only [idx]; rw [dite_eq_right hnlt]
        congr 1; ext; dsimp; omega
      have hcβ := hc_idx ⟨k + β.1, by omega⟩
      rw [hidx_eq] at hcβ
      have hsub := mul_div_mul_sub_eq hp.pos hpq
        (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁ ⟨k + β.1, by omega⟩).1
        (InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂ ⟨k + β.1, by omega⟩).1
        (c (tailCoord hδm β)) hcβ.symm
      calc ((q / p : ℕ) : ZMod q) *
            ((((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                ⟨k + β.1, by omega⟩).1 : ZMod q) -
              ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                ⟨k + β.1, by omega⟩).1 : ZMod q)) *
              ((x (tailCoord hδm β)).1 : ZMod q))
          = (((q / p : ℕ) : ZMod q) *
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨k + β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨k + β.1, by omega⟩).1 : ZMod q))) *
              ((x (tailCoord hδm β)).1 : ZMod q) := by ring
        _ = (((q / p : ℕ) : ZMod q) * ((c (tailCoord hδm β)).val : ZMod q)) *
              ((x (tailCoord hδm β)).1 : ZMod q) := by rw [hsub]
        _ = ((q / p : ℕ) : ZMod q) *
              (((c (tailCoord hδm β)).val : ZMod q) * ((x (tailCoord hδm β)).1 : ZMod q)) := by ring
    calc constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ r
        = ((q / p : ℕ) : ZMod q) *
            (∑ β : Fin k,
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨β.1, by omega⟩).1 : ZMod q)) *
                ((x (P.last β)).1 : ZMod q)) +
          ((q / p : ℕ) : ZMod q) *
            (∑ β : Fin δ,
              (((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                  ⟨k + β.1, by omega⟩).1 : ZMod q) -
                ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                  ⟨k + β.1, by omega⟩).1 : ZMod q)) *
                ((x (tailCoord hδm β)).1 : ZMod q)) := by rw [hcode, mul_add]
      _ = ((q / p : ℕ) : ZMod q) *
            ((∑ β : Fin k, ((c (P.last β)).val : ZMod q) * ((x (P.last β)).1 : ZMod q)) +
             (∑ β : Fin δ,
               ((c (tailCoord hδm β)).val : ZMod q) * ((x (tailCoord hδm β)).1 : ZMod q))) := by
            rw [hscale1, hscale2, ← mul_add]
      _ = 0 + ((q / p : ℕ) : ZMod q) *
            ∑ i : Fin m, ((c i).val : ZMod q) * ((x i).1 : ZMod q) := by
            rw [← hsum_idx, ← hsum_all, zero_add]
  simp_rw [hdiff_r]
  exact sum_rootOfUnity_linear_littleEndian_eq_zero hp hq hpq c hc_exists 0

/-- Injectivity of `phaseCodeSet hq (constructedCodeSet ...)`. -/
theorem constructedCodeSet_injective {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ ≤ m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    Function.Injective (phaseCodeSet hq (constructedCodeSet hp.pos hδm P lam lam0)) := by
  intro t₁ t₂ heq
  by_contra ht
  have hzero := qaryCodeSetACCF_zero_of_ne hp hq hpq hδm P lam lam0 ht
  rw [qaryCodeSetACCF_eq_aperiodicCrossCorrSum, ← phaseCodeSet_apply, ← phaseCodeSet_apply, heq,
    ← Matrix.aperiodicAutoCorrSum_apply,
    Matrix.aperiodicAutoCorrSum_zero_of_norm_eq_one (norm_phaseCodeSet hq _ _)] at hzero
  have hpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
    have : 0 < p ^ k := pow_pos hp.pos k
    have : 0 < p ^ m := pow_pos hp.pos m
    positivity
  have hne : (((p ^ k : ℕ) : ℂ) * ((p ^ m : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact hne hzero

private lemma constructedCodeSet_nonneg_lag_eq_zero {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (hδm : δ < m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t₁ t₂ : Fin (p ^ (k + δ))) {d : ℕ} (hd_pos : 0 < d)
    (hd_mem : d ∈ InformationTheory.symmZCZSet (p ^ m) (p ^ (m - δ) - 1)) :
    qaryCodeSetACCF hq (constructedCodeSet hp.pos hδm.le P lam lam0 t₁)
      (constructedCodeSet hp.pos hδm.le P lam lam0 t₂) (d : ℤ) = 0 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd_lt : d < p ^ m := by
    rw [InformationTheory.mem_symmZCZSet_iff] at hd_mem
    omega
  have hsum_eq :
      qaryCodeSetACCF hq (constructedCodeSet hp.pos hδm.le P lam lam0 t₁)
        (constructedCodeSet hp.pos hδm.le P lam lam0 t₂) (d : ℤ) =
      ∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        (if h : r.1 + d < p ^ m then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0) := by
    rw [qaryCodeSetACCF_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [qaryACCF_eq_piecewise]
    have h0 : (0 : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ ((p ^ m : ℕ) : ℤ) - 1 := by omega
    rw [dite_eq_left h0]
    simp only [Int.toNat_natCast]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun r : Fin (p ^ m) ↦ r.1 + d < p ^ m)
      (fun r : Fin (p ^ m) ↦
        if h : r.1 + d < p ^ m then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0)
    have hzero_out :
        (∑ r ∈ Finset.univ.filter (fun r : Fin (p ^ m) ↦ ¬ (r.1 + d < p ^ m)),
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      exact dite_eq_right (Finset.mem_filter.mp hr).2
    rw [← hsplit, hzero_out, add_zero]
    refine Finset.sum_bij (s := Finset.univ)
        (t := Finset.univ.filter (fun r : Fin (p ^ m) ↦ r.1 + d < p ^ m))
        (fun (i : Fin (p ^ m - d)) _ ↦
          (⟨i.1, by have := i.2; omega⟩ : Fin (p ^ m)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := i.2; dsimp; omega⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := p ^ m)) h))
        (fun r hr ↦ by
          have hlt := (Finset.mem_filter.mp hr).2
          exact ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun (i : Fin (p ^ m - d)) _ ↦ by
          dsimp only
          have hlt : i.1 + d < p ^ m := by have := i.2; omega
          rw [dite_eq_left hlt])
  rw [hsum_eq]
  let isCaseII : Fin (p ^ m) → Prop := fun r ↦
    ∃ h : r.1 + d < p ^ m,
      ∀ β : Fin k,
        InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
          InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β)
  have hpart_r : ∀ (σ : Fin (p ^ k)) (r : Fin (p ^ m)),
      (if h : r.1 + d < p ^ m then
        InformationTheory.rootOfUnity q hq
          (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
            constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
      else 0) =
      (if isCaseII r then
        if h : r.1 + d < p ^ m then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0
      else 0) +
      (if ¬ isCaseII r then
        if h : r.1 + d < p ^ m then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0
      else 0) := by
    intro σ r
    by_cases hII : isCaseII r
    · rw [ite_eq_left hII, ite_eq_right (not_not.mpr hII), add_zero]
    · rw [ite_eq_right hII, ite_eq_left hII, zero_add]
  have hsum_split :
      (∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        if h : r.1 + d < p ^ m then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0) =
      (∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        if isCaseII r then
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) +
      (∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        if ¬ isCaseII r then
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hpart_r σ r
  rw [hsum_split]
  have hsum_II :
      (∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        if isCaseII r then
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hrew : ∀ r : Fin (p ^ m),
        (if isCaseII r then
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) =
        (if h : r.1 + d < p ^ m then
          if ∀ β : Fin k,
              InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
                InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β) then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) := by
      intro r
      by_cases h : r.1 + d < p ^ m
      · by_cases hf : ∀ β : Fin k,
            InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
              InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β)
        · have hII : isCaseII r := ⟨h, hf⟩
          rw [ite_eq_left hII]
          simp only [dite_eq_left h, ite_eq_left hf]
        · have hnII : ¬ isCaseII r := fun ⟨_, hf'⟩ ↦ hf hf'
          rw [ite_eq_right hnII]
          simp only [dite_eq_left h, ite_eq_right hf]
      · have hnII : ¬ isCaseII r := fun ⟨h', _⟩ ↦ h h'
        rw [ite_eq_right hnII]
        simp only [dite_eq_right h]
    simp_rw [hrew]
    exact caseII_total_sum_eq_zero hp hq hpq hδm P lam lam0 t₁ t₂ σ hd_pos hd_mem
  have hsum_I :
      (∑ σ : Fin (p ^ k), ∑ r : Fin (p ^ m),
        if ¬ isCaseII r then
          if h : r.1 + d < p ^ m then
            InformationTheory.rootOfUnity q hq
              (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
          else 0
        else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hII : isCaseII r
    · simp_rw [ite_eq_right (not_not.mpr hII)]
      exact Finset.sum_const_zero
    · simp_rw [ite_eq_left hII]
      by_cases h : r.1 + d < p ^ m
      · simp_rw [dite_eq_left h]
        have hex_β : ∃ β₀ : Fin k,
            InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀) ≠
              InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β₀) := by
          by_contra hall
          push Not at hall
          exact hII ⟨h, hall⟩
        obtain ⟨β₀, hne⟩ := hex_β
        exact caseI_total_sum_eq_zero hp hq hpq hδm.le P lam lam0 t₁ t₂ hne
      · simp_rw [dite_eq_right h]
        exact Finset.sum_const_zero
  rw [hsum_II, hsum_I, add_zero]

/-- **Theorem 1 (`\label{thm5.1}`, SZCCS property)**: For any prime $p$, $q > 0$ with $p \mid q$,
$0 \le \delta < m$, $1 \le k \le m - \delta$, any `PathPartition m δ k`, and arbitrary linear
coefficients $\lambda_l, \lambda_0 \in \mathbb{Z}_q$, the constructed family
`constructedCodeSet` is a $q$-ary symmetrical $(p^{k+\delta}, p^k, p^m, p^{m-\delta} - 1)$-ZCCS. -/
theorem theorem1_constructedCodeSet_isSZCCS {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (hδm : δ < m) (P : PathPartition m δ k) (lam : Fin m → ZMod q)
    (lam0 : ZMod q) :
    IsQarySZCCS hq (constructedCodeSet hp.pos hδm.le P lam lam0) (p ^ (m - δ) - 1) := by
  rw [isQarySZCCS_def, InformationTheory.isSymmetricalZCCS_iff]
  refine ⟨constructedCodeSet_injective hp hq hpq hδm.le P lam lam0, ?_, ?_⟩
  · intro t τ hτ_mem
    have hd_pos : 0 < τ.natAbs := by
      rw [InformationTheory.mem_symmZCZSet_iff] at hτ_mem
      omega
    have hcorr :
        Matrix.aperiodicAutoCorrSum
          (phaseCodeSet hq (constructedCodeSet hp.pos hδm.le P lam lam0) t) τ =
        qaryCodeSetACCF hq (constructedCodeSet hp.pos hδm.le P lam lam0 t)
          (constructedCodeSet hp.pos hδm.le P lam lam0 t) τ := by
      simp only [phaseCodeSet_apply]
      rw [Matrix.aperiodicAutoCorrSum_apply, ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum]
    rw [hcorr]
    rcases le_or_gt 0 τ with hnonneg | hneg
    · have hτ_eq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      rw [hτ_eq]
      exact constructedCodeSet_nonneg_lag_eq_zero hp hq hpq hδm P lam lam0 t t hd_pos hτ_mem
    · have hτ_eq : τ = -((τ.natAbs : ℤ)) := by
        have := Int.ofNat_natAbs_of_nonpos hneg.le
        omega
      rw [hτ_eq, qaryCodeSetACCF_eq_aperiodicCrossCorrSum,
        Matrix.aperiodicCrossCorrSum_neg,
        ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum,
        constructedCodeSet_nonneg_lag_eq_zero hp hq hpq hδm P lam lam0 t t hd_pos hτ_mem,
        star_zero]
  · intro t₁ t₂ ht τ hτ_mem
    rw [Finset.mem_insert] at hτ_mem
    have hcorr :
        Matrix.aperiodicCrossCorrSum
          (phaseCodeSet hq (constructedCodeSet hp.pos hδm.le P lam lam0) t₁)
          (phaseCodeSet hq (constructedCodeSet hp.pos hδm.le P lam lam0) t₂) τ =
        qaryCodeSetACCF hq (constructedCodeSet hp.pos hδm.le P lam lam0 t₁)
          (constructedCodeSet hp.pos hδm.le P lam lam0 t₂) τ := by
      simp only [phaseCodeSet_apply]
      rw [← qaryCodeSetACCF_eq_aperiodicCrossCorrSum]
    rw [hcorr]
    rcases hτ_mem with h0 | hmem
    · have hτ0 : τ = 0 := Int.natAbs_eq_zero.mp h0
      rw [hτ0]
      exact qaryCodeSetACCF_zero_of_ne hp hq hpq hδm.le P lam lam0 ht
    · have hd_pos : 0 < τ.natAbs := by
        rw [InformationTheory.mem_symmZCZSet_iff] at hmem
        omega
      rcases le_or_gt 0 τ with hnonneg | hneg
      · have hτ_eq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
        rw [hτ_eq]
        exact constructedCodeSet_nonneg_lag_eq_zero hp hq hpq hδm P lam lam0 t₁ t₂ hd_pos hmem
      · have hτ_eq : τ = -((τ.natAbs : ℤ)) := by
          have := Int.ofNat_natAbs_of_nonpos hneg.le
          omega
        rw [hτ_eq, qaryCodeSetACCF_eq_aperiodicCrossCorrSum,
          Matrix.aperiodicCrossCorrSum_neg,
          ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum,
          constructedCodeSet_nonneg_lag_eq_zero hp hq hpq hδm P lam lam0 t₂ t₁ hd_pos hmem,
          star_zero]

/-- **Theorem 1 (`\label{thm5.1}`, optimality)**: The constructed symmetrical
$(p^{k+\delta}, p^k, p^m, p^{m-\delta} - 1)$-ZCCS attains the Lemma 1 upper bound
$K = p^{k+\delta} = M \lfloor N / (Z + 1) \rfloor = p^k \lfloor p^m / p^{m-\delta} \rfloor$. -/
theorem theorem1_constructedCodeSet_isOptimalSZCCS {p q m δ k : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (hδm : δ < m) (P : PathPartition m δ k) (lam : Fin m → ZMod q)
    (lam0 : ZMod q) :
    IsQaryOptimalSZCCS hq (constructedCodeSet hp.pos hδm.le P lam lam0) (p ^ (m - δ) - 1) := by
  rw [isQaryOptimalSZCCS_def, InformationTheory.isOptimalSymmetricalZCCS_iff, ← isQarySZCCS_def]
  refine ⟨theorem1_constructedCodeSet_isSZCCS hp hq hpq hδm P lam lam0, ?_⟩
  have hpow_pos : 1 ≤ p ^ (m - δ) := Nat.one_le_pow (m - δ) p hp.pos
  have hZ1 : (p ^ (m - δ) - 1) + 1 = p ^ (m - δ) := by omega
  have hdiv : p ^ m / p ^ (m - δ) = p ^ δ := by
    have hmul : p ^ m = p ^ (m - δ) * p ^ δ := by
      rw [← pow_add, show (m - δ) + δ = m by omega]
    rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hdvd : p ^ (m - δ) ∣ p ^ m := ⟨p ^ δ, by rw [← pow_add, show (m - δ) + δ = m by omega]⟩
  rw [hZ1, Nat.mul_div_assoc _ hdvd, hdiv, ← pow_add]

/-- Explicit contiguous path partition of $\{0, \dots, m - \delta - 1\}$ into $k$ nonempty blocks
for any $1 \le k \le m - \delta$: the first $k - 1$ paths have length $1$ (`{0}`, ..., `{k - 2}`)
and the last path has length $(m - \delta) - (k - 1)$ (`{k - 1, ..., m - δ - 1}`). -/
def contiguousPartition {m δ k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ m - δ) :
    PathPartition m δ k where
  len β := if β.1 + 1 < k then 1 else (m - δ) - (k - 1)
  len_pos β := by
    split_ifs <;> omega
  π β :=
    { toFun := fun γ ↦
        ⟨β.1 + γ.1, by
          have hγ : γ.1 < (if β.1 + 1 < k then 1 else (m - δ) - (k - 1)) := γ.2
          split_ifs at hγ <;> omega⟩
      inj' := fun γ₁ γ₂ h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega) }
  disjoint {β₁ β₂} hne γ₁ γ₂ h := by
    have h1 := γ₁.2
    have h2 := γ₂.2
    have hβ₁ := β₁.2
    have hβ₂ := β₂.2
    have hv : β₁.1 + γ₁.1 = β₂.1 + γ₂.1 := congrArg Fin.val h
    have hβ_ne : β₁.1 ≠ β₂.1 := fun heq ↦ hne (Fin.ext heq)
    by_cases hb1 : β₁.1 + 1 < k <;> by_cases hb2 : β₂.1 + 1 < k
    · have hg1 : γ₁.1 < 1 := by simpa [hb1] using h1
      have hg2 : γ₂.1 < 1 := by simpa [hb2] using h2
      omega
    · have hg1 : γ₁.1 < 1 := by simpa [hb1] using h1
      omega
    · have hg2 : γ₂.1 < 1 := by simpa [hb2] using h2
      omega
    · omega
  cover i := by
    have hi_lt := i.2
    by_cases hi : i.1 < k - 1
    · refine ⟨⟨i.1, by omega⟩, ⟨0, by dsimp only; split_ifs <;> omega⟩, Fin.ext ?_⟩
      change i.1 + 0 = i.1
      omega
    · refine ⟨⟨k - 1, by omega⟩,
        ⟨i.1 - (k - 1), by dsimp only; split_ifs <;> omega⟩,
        Fin.ext ?_⟩
      change (k - 1) + (i.1 - (k - 1)) = i.1
      omega

/-- Path length of `contiguousPartition`. -/
@[simp]
theorem contiguousPartition_len {m δ k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ m - δ) (β : Fin k) :
    (contiguousPartition hk_pos hk_le).len β =
      if β.1 + 1 < k then 1 else (m - δ) - (k - 1) := by
  rfl

/-- Path embedding of `contiguousPartition`. -/
@[simp]
theorem contiguousPartition_embed {m δ k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ m - δ)
    (β : Fin k) (γ : Fin ((contiguousPartition hk_pos hk_le).len β)) :
    (contiguousPartition hk_pos hk_le).embed β γ =
      ⟨β.1 + γ.1, by
        have hγ := γ.2.trans_eq (contiguousPartition_len hk_pos hk_le β)
        split_ifs at hγ <;> omega⟩ := by
  rw [PathPartition.embed_def]
  rfl

/-- **Concrete non-vacuity witness for Theorem 1**: for $(p, q, m, \delta, k) = (3, 3, 3, 1, 1)$,
`constructedCodeSet` produces a valid, unimodular, optimal ternary symmetrical $(9, 3, 27, 8)$-ZCCS.
-/
theorem theorem1_nonvacuous_witness :
    let P := contiguousPartition (m := 3) (δ := 1) (k := 1) (by decide) (by decide)
    let C := constructedCodeSet (by decide : 0 < 3) (by decide : 1 ≤ 3) P (fun _ ↦ (0 : ZMod 3)) 0
    IsQaryOptimalSZCCS (by decide : 0 < 3) C 8 ∧
      (∀ (t : Fin 9) (σ : Fin 3) (r : Fin 27), ‖phaseCodeSet (by decide : 0 < 3) C t σ r‖ = 1) := by
  refine ⟨?_, fun t σ r ↦ norm_phaseCodeSet (by decide : 0 < 3) _ t σ r⟩
  exact theorem1_constructedCodeSet_isOptimalSZCCS (by decide : Nat.Prime 3)
    (by decide : 0 < 3) (by decide : 3 ∣ 3) (by decide : 1 < 3) _ _ _

end MainTheorem

end Papers.arxiv_2305_01442
