module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.Preliminaries

/-!
# Partitioned Quadratic GBF Difference and Linear EBF Balance (`arXiv:2308.04676v1`, Section 3)

This module formalizes the partitioned quadratic generalized Boolean function difference identity
and the linear extended Boolean function balancedness lemma from Section 3 of Hongyang Xiao and
Xiwang Cao, *"New Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code
Sets Based on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.cyQuadGBF`, `Papers.arxiv_2308_04676.cyQuadGBF_def`,
  `Papers.arxiv_2308_04676.cyQuadGBF_apply`: partitioned quadratic generalized Boolean function
  over $\mathbb{Z}/q\mathbb{Z}$.
* `Papers.arxiv_2308_04676.partitioned_quadratic_diff`: sign-inversion difference identity
  $f(i) - f(j) - f(i') + f(j') \equiv q / 2 \pmod q$ under binary bit-flipping at
  $\pi_{\alpha_1}(\beta_1 - 1)$ for even $q$.
* `Papers.arxiv_2308_04676.linear_ebf_balanced`: single-digit orbit cancellation and full-prefix
  balancedness for linear combinations of coordinate extended Boolean functions.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 3):
  - Lemma 3.4 (`\label{lem1}`, lines 197–209): `cyQuadGBF`, `partitioned_quadratic_diff`.
  - Lemma 3.5 (`\label{lem3}`, lines 210–216): `linear_ebf_balanced`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section3QuadLinear

/-- Partitioned quadratic generalized Boolean function over $\mathbb{Z}/q\mathbb{Z}$ associated to
a partition $\pi \colon (\Sigma \alpha, \mathrm{Fin}\,m_\alpha) \simeq \mathrm{Fin}\,m$:
$$f(x) = \frac{q}{2}\sum_{\alpha=1}^d \sum_{\beta=1}^{m_\alpha - 1}
  x_{\pi_\alpha(\beta)} x_{\pi_\alpha(\beta+1)} + \sum_{s=1}^m c_s x_s + c_0.$$ -/
def cyQuadGBF (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (c₁ : Fin m → ZMod q) (c₀ : ZMod q) :
    ExtendedBooleanFun q m :=
  fun x ↦
    ((q / 2 : ℕ) : ZMod q) *
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
    (∑ s : Fin m, c₁ s * x s) + c₀

/-- Definitional unfolding equation for `cyQuadGBF`. -/
theorem cyQuadGBF_def (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (c₁ : Fin m → ZMod q) (c₀ : ZMod q) :
    cyQuadGBF q m d len π c₁ c₀ = fun x ↦
      ((q / 2 : ℕ) : ZMod q) *
        (∑ α : Fin d, ∑ β : Fin (len α - 1),
          x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      (∑ s : Fin m, c₁ s * x s) + c₀ := rfl

/-- Pointwise evaluation equation for `cyQuadGBF`. -/
@[simp]
theorem cyQuadGBF_apply (q m d : ℕ) (len : Fin d → ℕ)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (c₁ : Fin m → ZMod q) (c₀ : ZMod q) (x : Fin m → ZMod q) :
    cyQuadGBF q m d len π c₁ c₀ x =
      ((q / 2 : ℕ) : ZMod q) *
        (∑ α : Fin d, ∑ β : Fin (len α - 1),
          x (π ⟨α, ⟨β.val, by omega⟩⟩) * x (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      (∑ s : Fin m, c₁ s * x s) + c₀ := rfl

/-- Sign-inversion identity for partitioned quadratic generalized Boolean functions: for even $q$,
a partition $\{I_1, \dots, I_d\}$ of $\{0, \dots, m - 1\}$ with bijections
$\pi_\alpha \colon \mathrm{Fin}\,m_\alpha \to I_\alpha$, a block $\alpha_1 \in \mathrm{Fin}\,d$,
and the first differing position $\beta_1 \ge 1$ in block $\alpha_1$ where the binary digits of
$i, j < 2^m$ satisfy $i_{\pi_{\alpha_1}(\beta_1)} \neq j_{\pi_{\alpha_1}(\beta_1)}$, flipping bit
$\pi_{\alpha_1}(\beta_1 - 1)$ in $i \mapsto i'$ and $j \mapsto j'$ yields
$f(i) - f(j) - f(i') + f(j') = q / 2$ in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem partitioned_quadratic_diff {q m d : ℕ} (hq_even : Even q)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (i j : ℕ) (hi : i < 2 ^ m) (hj : j < 2 ^ m)
    (α₁ : Fin d) (β₁ : Fin (len α₁)) (hβ₁_pos : 0 < β₁.val)
    (hβ₁_min : ∀ β : Fin (len α₁), β < β₁ →
      qDigit 2 i (π ⟨α₁, β⟩).val =
        qDigit 2 j (π ⟨α₁, β⟩).val)
    (hβ₁_ne : qDigit 2 i (π ⟨α₁, β₁⟩).val ≠
      qDigit 2 j (π ⟨α₁, β₁⟩).val) :
    let s_star := π ⟨α₁, ⟨β₁.val - 1, by omega⟩⟩
    let i' := qShiftDigit 2 m i s_star 1
    let j' := qShiftDigit 2 m j s_star 1
    let f := cyQuadGBF q m d len π c₁ c₀
    gbfSeq q m (2 ^ m) f ⟨i, hi⟩ - gbfSeq q m (2 ^ m) f ⟨j, hj⟩ -
      gbfSeq q m (2 ^ m) f ⟨i', qShiftDigit_lt (by decide) s_star 1⟩ +
      gbfSeq q m (2 ^ m) f ⟨j', qShiftDigit_lt (by decide) s_star 1⟩ =
      ((q / 2 : ℕ) : ZMod q) := by
  obtain ⟨r, hr_eq⟩ := hq_even
  have hq_eq : q = 2 * r := by omega
  subst hq_eq
  have hhalf : ((2 * r) / 2 : ℕ) = r := by omega
  intro s_star i' j' f
  let xi : Fin m → ZMod 2 := qDigits 2 m i
  let xj : Fin m → ZMod 2 := qDigits 2 m j
  let xi' : Fin m → ZMod 2 := qDigits 2 m i'
  let xj' : Fin m → ZMod 2 := qDigits 2 m j'
  have hxi_eq : ∀ s : Fin m, xi s = qDigit 2 i s.val := fun _ ↦
    qDigits_apply 2 m i _
  have hxj_eq : ∀ s : Fin m, xj s = qDigit 2 j s.val := fun _ ↦
    qDigits_apply 2 m j _
  have hxi'_self : xi' s_star = xi s_star + 1 := by
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_self (by decide) s_star 1
  have hxj'_self : xj' s_star = xj s_star + 1 := by
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_self (by decide) s_star 1
  have hxi'_ne : ∀ t : Fin m, t ≠ s_star → xi' t = xi t := by
    intro t ht
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_ne (by decide) ht 1
  have hxj'_ne : ∀ t : Fin m, t ≠ s_star → xj' t = xj t := by
    intro t ht
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_ne (by decide) ht 1
  have hagree_star : xi s_star = xj s_star := by
    rw [hxi_eq, hxj_eq]
    exact hβ₁_min ⟨β₁.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hagree'_star : xi' s_star = xj' s_star := by
    rw [hxi'_self, hxj'_self, hagree_star]
  have hlin_eq : (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xi' t)) -
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xj' t)) =
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xi t)) -
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xj t)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : t = s_star
    · subst hts
      rw [hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne t hts, hxj'_ne t hts]
  have hquad_eq : ((r : ZMod (2 * r)) *
      ((∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) -
       (∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))))) =
      ((r : ZMod (2 * r)) *
      ((∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xi (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) -
       (∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xj (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩))))) +
      (r : ZMod (2 * r)) := by
    have hβ₁_lt : β₁.val < len α₁ := β₁.isLt
    have hβ₁_pos' : 0 < β₁.val := hβ₁_pos
    let β₀ : Fin (len α₁ - 1) := ⟨β₁.val - 1, by omega⟩
    have hβ₀_val : β₀.val = β₁.val - 1 := rfl
    have hβ₀_eq : (⟨β₀.val, by omega⟩ : Fin (len α₁)) = ⟨β₁.val - 1, by omega⟩ := rfl
    have hβ₀_succ : (⟨β₀.val + 1, by omega⟩ : Fin (len α₁)) = β₁ := by
      ext
      dsimp
      omega
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit_α : ∀ α : Fin d,
        ((∑ β : Fin (len α - 1),
          bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
            bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) -
         (∑ β : Fin (len α - 1),
          bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
            bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)))) =
        ((∑ β : Fin (len α - 1),
          bitZMod (2 * r) (xi (π ⟨α, ⟨β.val, by omega⟩⟩)) *
            bitZMod (2 * r) (xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) -
         (∑ β : Fin (len α - 1),
          bitZMod (2 * r) (xj (π ⟨α, ⟨β.val, by omega⟩⟩)) *
            bitZMod (2 * r) (xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩)))) +
        (if α = α₁ then
          (bitZMod (2 * r) (xi s_star + 1) - bitZMod (2 * r) (xi s_star)) *
            (bitZMod (2 * r) (xi (π ⟨α₁, β₁⟩)) - bitZMod (2 * r) (xj (π ⟨α₁, β₁⟩)))
        else 0) := by
      intro α
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      by_cases hα : α = α₁
      · rcases hα with rfl
        rw [ite_eq_left rfl]
        have hsplit_β : ∀ β : Fin (len α - 1),
            (bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
              bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
             bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1 - 1, by omega⟩⟩)) *
              bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) =
            (bitZMod (2 * r) (xi (π ⟨α, ⟨β.val, by omega⟩⟩)) *
              bitZMod (2 * r) (xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) -
             bitZMod (2 * r) (xj (π ⟨α, ⟨β.val, by omega⟩⟩)) *
              bitZMod (2 * r) (xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
            (if β = β₀ then
              (bitZMod (2 * r) (xi s_star + 1) - bitZMod (2 * r) (xi s_star)) *
                (bitZMod (2 * r) (xi (π ⟨α, β₁⟩)) - bitZMod (2 * r) (xj (π ⟨α, β₁⟩)))
            else 0) := by
          intro β
          have hsub_add : (⟨β.val + 1 - 1, by omega⟩ : Fin (len α)) = ⟨β.val, by omega⟩ := rfl
          rw [hsub_add]
          by_cases hβ : β = β₀
          · rcases hβ with rfl
            have hp1 : π ⟨α, ⟨β₀.val, by omega⟩⟩ = s_star := rfl
            have hp2 : π ⟨α, ⟨β₀.val + 1, by omega⟩⟩ = π ⟨α, β₁⟩ := by
              rw [hβ₀_succ]
            have hne_succ : π ⟨α, β₁⟩ ≠ s_star := by
              intro heq
              have hinj := π.injective heq
              have hsnd := Sigma.ext_iff.mp hinj
              have hv := Fin.mk.inj (eq_of_heq hsnd.2)
              omega
            rw [hp1, hp2, hxi'_self, hxj'_self, hxi'_ne _ hne_succ, hxj'_ne _ hne_succ,
              hagree_star, ite_eq_left rfl]
            ring
          · rw [ite_eq_right hβ, add_zero]
            have hne1 : π ⟨α, ⟨β.val, by omega⟩⟩ ≠ s_star := by
              intro heq
              have hsnd := (Sigma.ext_iff.mp (π.injective heq)).2
              have hv := Fin.mk.inj (eq_of_heq hsnd)
              exact hβ (Fin.ext hv)
            rw [hxi'_ne _ hne1, hxj'_ne _ hne1]
            by_cases hne2 : π ⟨α, ⟨β.val + 1, by omega⟩⟩ = s_star
            · have hsnd := (Sigma.ext_iff.mp (π.injective hne2)).2
              have hv := Fin.mk.inj (eq_of_heq hsnd)
              have hβ_lt : (⟨β.val, by omega⟩ : Fin (len α)) < β₁ :=
                Fin.mk_lt_mk.mpr (by omega)
              have h1 : xi (π ⟨α, ⟨β.val, by omega⟩⟩) = xj (π ⟨α, ⟨β.val, by omega⟩⟩) := by
                rw [hxi_eq, hxj_eq]
                exact hβ₁_min ⟨β.val, by omega⟩ hβ_lt
              rw [hne2, h1, hagree_star, hagree'_star, sub_self, sub_self]
            · rw [hxi'_ne _ hne2, hxj'_ne _ hne2]
        simp_rw [show ∀ β : Fin (len α - 1),
          (⟨β.val + 1 - 1, by omega⟩ : Fin (len α)) = ⟨β.val, by omega⟩ from fun _ ↦ rfl]
          at hsplit_β
        simp_rw [hsplit_β, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      · rw [ite_eq_right hα, add_zero]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hne1 : π ⟨α, ⟨β.val, by omega⟩⟩ ≠ s_star := by
          intro heq
          exact hα (Sigma.ext_iff.mp (π.injective heq)).1
        have hne2 : π ⟨α, ⟨β.val + 1, by omega⟩⟩ ≠ s_star := by
          intro heq
          exact hα (Sigma.ext_iff.mp (π.injective heq)).1
        rw [hxi'_ne _ hne1, hxj'_ne _ hne1, hxi'_ne _ hne2, hxj'_ne _ hne2]
    simp_rw [hsplit_α, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add]
    have hflip := half_mul_bit_flip (r := r) (xi s_star) hβ₁_ne
    rw [← hxi_eq, ← hxj_eq] at hflip
    rw [hflip]
  have hswap : gbfSeq (2 * r) m (2 ^ m) f ⟨i, hi⟩ - gbfSeq (2 * r) m (2 ^ m) f ⟨j, hj⟩ -
      gbfSeq (2 * r) m (2 ^ m) f ⟨i', qShiftDigit_lt (by decide) s_star 1⟩ +
      gbfSeq (2 * r) m (2 ^ m) f ⟨j', qShiftDigit_lt (by decide) s_star 1⟩ =
      ((gbfSeq (2 * r) m (2 ^ m) f ⟨i, hi⟩ - gbfSeq (2 * r) m (2 ^ m) f ⟨j, hj⟩) -
       (gbfSeq (2 * r) m (2 ^ m) f ⟨i', qShiftDigit_lt (by decide) s_star 1⟩ -
        gbfSeq (2 * r) m (2 ^ m) f
          ⟨j', qShiftDigit_lt (by decide) s_star 1⟩)) := by
    ring
  rw [hswap]
  simp only [gbfSeq_def, f, cyQuadGBF, hhalf]
  have hdiff_ij' : ((r : ZMod (2 * r)) *
      ∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      ∑ s : Fin m, c₁ s * bitZMod (2 * r) (xi' s) + c₀ -
      ((r : ZMod (2 * r)) *
      ∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      ∑ s : Fin m, c₁ s * bitZMod (2 * r) (xj' s) + c₀)) =
      ((r : ZMod (2 * r)) *
      ∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xi (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xi (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      ∑ s : Fin m, c₁ s * bitZMod (2 * r) (xi s) + c₀ -
      ((r : ZMod (2 * r)) *
      ∑ α : Fin d, ∑ β : Fin (len α - 1),
        bitZMod (2 * r) (xj (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          bitZMod (2 * r) (xj (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) +
      ∑ s : Fin m, c₁ s * bitZMod (2 * r) (xj s) + c₀)) + (r : ZMod (2 * r)) := by
    calc
      _ = ((r : ZMod (2 * r)) *
            ((∑ α : Fin d, ∑ β : Fin (len α - 1),
              bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
                bitZMod (2 * r) (xi' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) -
             (∑ α : Fin d, ∑ β : Fin (len α - 1),
              bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val, by omega⟩⟩)) *
                bitZMod (2 * r) (xj' (π ⟨α, ⟨β.val + 1, by omega⟩⟩))))) +
          ((∑ s : Fin m, c₁ s * bitZMod (2 * r) (xi' s)) -
           (∑ s : Fin m, c₁ s * bitZMod (2 * r) (xj' s))) := by ring
      _ = _ := by
        rw [hquad_eq, hlin_eq]
        ring
  change _ - _ = (r : ZMod (2 * r))
  rw [hdiff_ij']
  have hneg_r : -(r : ZMod (2 * r)) = (r : ZMod (2 * r)) := by
    symm
    apply eq_neg_of_add_eq_zero_left
    have h2r : (r : ZMod (2 * r)) + (r : ZMod (2 * r)) = ((2 * r : ℕ) : ZMod (2 * r)) := by
      push_cast
      ring
    rw [h2r, ZMod.natCast_self]
  calc
    _ = -(r : ZMod (2 * r)) := by ring
    _ = (r : ZMod (2 * r)) := hneg_r

/-- Let $\mathbf{u} = \sum_{k=0}^{d-1} a_k \mathbf{x}_{n_k}$ be a $q$-ary linear combination of
coordinate sequences with $q \ge 2$, $n_0 < n_1 < \dots < n_{d-1}$, $q^{n_0 + 1} \mid L$,
$L \le q^m$, and $a_0 \neq 0$. Then:
1. For every index $i < L$, the phase sum over the single-digit shift orbit
   $\{i^{(t)} \mid t \in \mathbb{Z}/q\mathbb{Z}\}$ vanishes:
   $\sum_{t \in \mathbb{Z}/q\mathbb{Z}} \xi^{u_{i^{(t)}}} = 0$.
2. The truncated length-$L$ sequence $\mathbf{u}$ is balanced: $\sum_{i=0}^{L-1} \xi^{u_i} = 0$. -/
theorem linear_ebf_balanced {q m L d : ℕ} [NeZero q] (hq : 2 ≤ q) (hLm : L ≤ q ^ m)
    (hd : 1 ≤ d) (n : Fin d → Fin m) (hn : StrictMono n) (a : Fin d → ZMod q)
    (ha0 : a ⟨0, hd⟩ ≠ 0) (hdvd : q ^ ((n ⟨0, hd⟩).val + 1) ∣ L) :
    let u : ExtendedBooleanFun q m := fun x ↦ ∑ k : Fin d, a k * x (n k)
    (∀ i : Fin L,
      ∑ t : ZMod q,
        phaseChar q
          (ebfSeq q m L u
            ⟨qShiftDigit q m i.val (n ⟨0, hd⟩) t,
             qShiftDigit_lt_of_dvd (by omega) i.isLt
               (lt_of_lt_of_le i.isLt hLm) (n ⟨0, hd⟩) (Nat.lt_succ_self _) hdvd t⟩) = 0) ∧
    (∑ i : Fin L, phaseChar q (ebfSeq q m L u i) = 0) := by
  intro u
  have hu_split : ∀ x : Fin m → ZMod q,
      u x = a ⟨0, hd⟩ * x (n ⟨0, hd⟩) +
        ∑ k : Fin d, if k.val = 0 then 0 else a k * x (n k) := by
    intro x
    dsimp only [u]
    have hsplit : (∑ k : Fin d, a k * x (n k)) =
        (∑ k : Fin d, if k.val = 0 then a k * x (n k) else 0) +
        (∑ k : Fin d, if k.val = 0 then 0 else a k * x (n k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk0 : k.val = 0
      · rw [ite_eq_left hk0, ite_eq_left hk0, add_zero]
      · rw [ite_eq_right hk0, ite_eq_right hk0, zero_add]
    have hfirst : (∑ k : Fin d, if k.val = 0 then a k * x (n k) else 0) =
        a ⟨0, hd⟩ * x (n ⟨0, hd⟩) := by
      have h1 : (∑ k : Fin d, if k.val = 0 then a k * x (n k) else 0) =
          ∑ k : Fin d, if k = ⟨0, hd⟩ then a ⟨0, hd⟩ * x (n ⟨0, hd⟩) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk0 : k = ⟨0, hd⟩
        · subst hk0
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          rw [ite_eq_right hv, ite_eq_right hk0]
      rw [h1]
      simp [Finset.sum_ite_eq']
    rw [hsplit, hfirst]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hterm : ∀ t : ZMod q,
        ebfSeq q m L u
          ⟨qShiftDigit q m i.val (n ⟨0, hd⟩) t,
           qShiftDigit_lt_of_dvd (by omega) i.isLt
             (lt_of_lt_of_le i.isLt hLm) (n ⟨0, hd⟩) (Nat.lt_succ_self _) hdvd t⟩ =
        ebfSeq q m L u i + a ⟨0, hd⟩ * t := by
      intro t
      rw [ebfSeq_apply, ebfSeq_apply, hu_split, hu_split]
      have hself : qDigits q m
          (qShiftDigit q m i.val (n ⟨0, hd⟩) t) (n ⟨0, hd⟩) =
          qDigits q m i.val (n ⟨0, hd⟩) + t := by
        rw [qDigits_def, qDigits_def]
        exact qDigit_qShiftDigit_self (by omega) (n ⟨0, hd⟩) t
      have hrest : (∑ k : Fin d, if k.val = 0 then 0 else a k *
          qDigits q m
            (qShiftDigit q m i.val (n ⟨0, hd⟩) t) (n k)) =
          ∑ k : Fin d, if k.val = 0 then 0 else a k *
            qDigits q m i.val (n k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk0
        · rfl
        · have hne : n k ≠ n ⟨0, hd⟩ := by
            intro heq
            exact hk0 (congrArg Fin.val (hn.injective heq))
          rw [qDigits_def, qDigits_def]
          dsimp only
          rw [qDigit_qShiftDigit_ne (by omega) hne t]
      rw [hself, hrest]
      ring
    simp_rw [hterm, phaseChar_add, ← Finset.mul_sum]
    rw [sum_phaseChar_mul_eq_zero ha0, mul_zero]
  · let g : ExtendedBooleanFun q m :=
      fun x ↦ ∑ k : Fin d, if k.val = 0 then 0 else a k * x (n k)
    have hg : ∀ x y : Fin m → ZMod q,
        (∀ s' : Fin m, s' ≠ n ⟨0, hd⟩ → x s' = y s') → g x = g y := by
      intro x y hxy
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk0
      · rfl
      · have hne : n k ≠ n ⟨0, hd⟩ := fun heq ↦ hk0 (congrArg Fin.val (hn.injective heq))
        rw [hxy (n k) hne]
    have hu_eq : ∀ i : Fin L, ebfSeq q m L u i =
        ebfSeq q m L (fun x ↦ a ⟨0, hd⟩ * x (n ⟨0, hd⟩) + g x) i := by
      intro i
      rw [ebfSeq_apply, ebfSeq_apply, hu_split]
    simp_rw [hu_eq]
    exact sum_phaseChar_ebfSeq_eq_zero (by omega) hLm (n ⟨0, hd⟩) hdvd
      (a ⟨0, hd⟩) ha0 g hg

end Section3QuadLinear

end Papers.arxiv_2308_04676
