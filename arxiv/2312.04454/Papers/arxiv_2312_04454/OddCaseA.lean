module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.OddBoundaryParseval
public import Papers.arxiv_2312_04454.PropOne

/-!
# Odd-Degree Case A Contradiction and Discrete Parseval Helpers (Section 6)

Discrete Parseval identities on `D`-th roots of unity, denominator-free geometric block
telescoping, sine-factor root counting, and the Proposition 1 contradiction (`main.tex:445-456`)
handling multi-pattern or non-antisymmetric odd-degree block decompositions in Section 6 of
Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms.

## Main declarations

- `discrete_parseval_eUnit_int`: discrete Parseval identity over `r ∈ range D` for `w : Fin D → ℤ`.
- `odd_pat_sq_sum_eq_half`: squared `ℓ²` norm `D / 2` of odd-supported `{±1}` patterns of even
  period `D`.
- `mul_eUnit_D_sub_one_geom_block`: pole-free multiplication form of geometric block telescoping.
- `encard_trigZeroCount_ge_of_sin_mul_zeros`: lower bound on `trigZeroCount` after removing the
  `D + 1` zeros of `sin(π D θ)` on `[0, 1]`.
- `odd_caseA_contradiction`: Proposition 1 contradiction (`main.tex:445-456`) whenever the block
  patterns `εFam` are not all equal to a single modulo-`D` antisymmetric pattern.

## Source correspondence

- `main.tex:445-456`: discrete Parseval calculation and Proposition 1 reduction in Section 6.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma sum_eUnit_div_zero_or_D (D : ℕ) (hD : 1 ≤ D) (a : ℤ) :
    ∑ r ∈ Finset.range D, eUnit ((a : ℝ) * (r : ℝ) / (D : ℝ)) =
      if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  let ζ : ℂ := eUnit ((a : ℝ) / (D : ℝ))
  have hpow : ∀ r : ℕ, eUnit ((a : ℝ) * (r : ℝ) / (D : ℝ)) = ζ ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, show (a : ℝ) * ((r : ℝ) + 1) / (D : ℝ) =
        (a : ℝ) * (r : ℝ) / (D : ℝ) + (a : ℝ) / (D : ℝ) by ring, eUnit_add, ih, pow_succ]
  simp_rw [hpow]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show (((D : ℤ) * q : ℤ) : ℝ) / (D : ℝ) = (q : ℝ) by push_cast; field_simp, eUnit_int]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      apply hdvd; dsimp only [ζ] at h1
      rw [eUnit_apply, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      rw [show 2 * (Real.pi : ℂ) * (((a : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * ((a : ℝ) / (D : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re,
        show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re] at him
      have hreal : (a : ℝ) / (D : ℝ) = (k : ℝ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
      exact ⟨k, by exact_mod_cast ((div_eq_iff hDne).mp hreal).trans (mul_comm _ _)⟩
    have hζ_pow : ζ ^ D = 1 := by
      rw [← hpow D, show (a : ℝ) * (D : ℝ) / (D : ℝ) = (a : ℝ) by field_simp, eUnit_int]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hζ_pow, sub_self])).resolve_right
      (sub_ne_zero.mpr hζ_ne)

public section

/-- Discrete Parseval identity over `D`-th roots of unity for any integer coefficient pattern
`w : Fin D → ℤ`. -/
theorem discrete_parseval_eUnit_int {D : ℕ} (hD : 1 ≤ D) (w : Fin D → ℤ) :
    ∑ r ∈ Finset.range D, ‖∑ m : Fin D, (w m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))‖ ^ 2 =
      (D : ℝ) * ∑ m : Fin D, ((w m : ℝ) ^ 2) := by
  let A : ℕ → ℂ := fun r ↦ ∑ m : Fin D, (w m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))
  have hC : ((∑ r ∈ Finset.range D, ‖A r‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsumC : ∑ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) =
      (((D : ℝ) * ∑ m : Fin D, ((w m : ℝ) ^ 2) : ℝ) : ℂ) := by
    have h1 : ∀ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) =
        ∑ m₁ : Fin D, ∑ m₂ : Fin D,
          (w m₁ : ℂ) * (w m₂ : ℂ) * eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) := by
      intro r _; dsimp only [A]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [map_mul, map_intCast, ← eUnit_neg, mul_mul_mul_comm, ← eUnit_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hswap : ∑ m₁ : Fin D, ∑ r ∈ Finset.range D, ∑ m₂ : Fin D,
          (w m₁ : ℂ) * (w m₂ : ℂ) * eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) =
        ∑ m₁ : Fin D, ∑ m₂ : Fin D, (w m₁ : ℂ) * (w m₂ : ℂ) *
          ∑ r ∈ Finset.range D, eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) := by
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hinner : ∀ m₁ m₂ : Fin D,
        ∑ r ∈ Finset.range D, eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) =
          if m₁ = m₂ then (D : ℂ) else 0 := fun m₁ m₂ ↦ by
      rw [sum_eUnit_div_zero_or_D D hD]; split_ifs with hdvd hEq hEq
      · rfl
      · exfalso; rcases hdvd with ⟨q, hq⟩
        have hlt1 : -(D : ℤ) < (m₁.val : ℤ) - (m₂.val : ℤ) := by have := m₂.isLt; omega
        have hlt2 : (m₁.val : ℤ) - (m₂.val : ℤ) < (D : ℤ) := by have := m₁.isLt; omega
        have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        subst hq0; apply hEq; ext; omega
      · exfalso; subst hEq; exact hdvd ⟨0, by simp⟩
      · rfl
    rw [hswap]; simp_rw [hinner]
    have hdiag : ∑ m₁ : Fin D, ∑ m₂ : Fin D,
          (w m₁ : ℂ) * (w m₂ : ℂ) * (if m₁ = m₂ then (D : ℂ) else 0) =
        ∑ m₁ : Fin D, (w m₁ : ℂ) * (w m₁ : ℂ) * (D : ℂ) :=
      Finset.sum_congr rfl fun m₁ _ ↦
        (Finset.sum_eq_single m₁ (fun _ _ hne ↦ by simp [hne.symm])
          fun h ↦ absurd (Finset.mem_univ m₁) h).trans (by simp)
    rw [hdiag]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ by ring
  exact Complex.ofReal_inj.mp (hC.trans hsumC)

/-- Squared `ℓ²` norm of any odd-supported `{±1}` pattern on `Fin (2 * M_D)` equals `M_D`. -/
theorem odd_pat_sq_sum_eq_half {D M_D : ℕ} (hD : D = 2 * M_D) (pat : Fin D → ℤ)
    (hp : ∀ m : Fin D, (Odd m.val → pat m = 1 ∨ pat m = -1) ∧ (Even m.val → pat m = 0)) :
    ∑ m : Fin D, ((pat m : ℝ) ^ 2) = (M_D : ℝ) := by
  let f_ev : Fin M_D → Fin D := fun u ↦ ⟨2 * u.val, by have := u.isLt; omega⟩
  let f_od : Fin M_D → Fin D := fun u ↦ ⟨2 * u.val + 1, by have := u.isLt; omega⟩
  have hdisj : Disjoint (Finset.univ.image f_ev) (Finset.univ.image f_od) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
    have hv := congrArg Fin.val heq; dsimp [f_ev, f_od] at hv; omega
  have hunion : Finset.univ.image f_ev ∪ Finset.univ.image f_od = Finset.univ := by
    ext m; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    rcases Nat.even_or_odd m.val with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨⟨u, by have := m.isLt; omega⟩, Fin.ext (by dsimp [f_ev]; omega)⟩
    · exact Or.inr ⟨⟨u, by have := m.isLt; omega⟩, Fin.ext (by dsimp [f_od]; omega)⟩
  have hbij : ∑ m : Fin D, ((pat m : ℝ) ^ 2) =
      ∑ u : Fin M_D, (((pat (f_ev u) : ℝ) ^ 2) + ((pat (f_od u) : ℝ) ^ 2)) := by
    symm
    calc ∑ u : Fin M_D, (((pat (f_ev u) : ℝ) ^ 2) + ((pat (f_od u) : ℝ) ^ 2))
        = (∑ u : Fin M_D, ((pat (f_ev u) : ℝ) ^ 2)) +
            ∑ u : Fin M_D, ((pat (f_od u) : ℝ) ^ 2) := Finset.sum_add_distrib
      _ = (∑ m ∈ Finset.univ.image f_ev, ((pat m : ℝ) ^ 2)) +
            ∑ m ∈ Finset.univ.image f_od, ((pat m : ℝ) ^ 2) := by
          rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; dsimp [f_ev] at hv; omega)),
            Finset.sum_image (fun u₁ _ u₂ _ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; dsimp [f_od] at hv; omega))]
      _ = ∑ m : Fin D, ((pat m : ℝ) ^ 2) := by rw [← Finset.sum_union hdisj, hunion]
  rw [hbij]
  have hterm_one : ∀ u : Fin M_D,
      ((pat (f_ev u) : ℝ) ^ 2) + ((pat (f_od u) : ℝ) ^ 2) = 1 := fun u ↦ by
    have he0 := (hp (f_ev u)).2 ⟨u.val, by dsimp [f_ev]; ring⟩
    rw [he0]
    rcases (hp (f_od u)).1 ⟨u.val, rfl⟩ with h1 | h1 <;> simp [h1]
  simp [hterm_one]

/-- Involutive negation `(D - m) % D` on `Fin D`. -/
def oddModNeg {D : ℕ} (hD : 1 ≤ D) (m : Fin D) : Fin D :=
  ⟨(D - m.val) % D, Nat.mod_lt _ hD⟩

@[simp]
theorem oddModNeg_involutive {D : ℕ} (hD : 1 ≤ D) (m : Fin D) :
    oddModNeg hD (oddModNeg hD m) = m := by
  ext; dsimp [oddModNeg]
  by_cases hm0 : m.val = 0
  · simp [hm0]
  · have := m.isLt
    have hinner : (D - m.val) % D = D - m.val := Nat.mod_eq_of_lt (by omega)
    rw [hinner, show D - (D - m.val) = m.val by omega, Nat.mod_eq_of_lt m.isLt]

theorem oddModNeg_val {D : ℕ} (hD : 1 ≤ D) (m : Fin D) :
    (oddModNeg hD m).val = (D - m.val) % D := by
  rfl

/-- Pole-free multiplication form of geometric block telescoping on `[k₁ * D, k₂ * D)`. -/
theorem mul_eUnit_D_sub_one_geom_block (D : ℕ) (hD : 1 ≤ D) (pat : Fin D → ℤ) (θ : ℝ) :
    ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      (eUnit ((D : ℝ) * θ) - 1) *
        ∑ n ∈ Finset.Ico (k₁ * D) (k₂ * D),
          (pat ⟨n % D, Nat.mod_lt n hD⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
      (∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
        (eUnit (((k₂ * D : ℕ) : ℝ) * θ) - eUnit (((k₁ * D : ℕ) : ℝ) * θ)) := by
  intro k₁ k₂ hk
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico (k₁ * D) ((k + 1) * D) =
        Finset.Ico (k₁ * D) (k * D) ∪ Finset.Ico (k * D) ((k + 1) * D) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : k₁ * D ≤ k * D := Nat.mul_le_mul_right D hk
      have h2 : k * D ≤ (k + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hdisj : Disjoint (Finset.Ico (k₁ * D) (k * D)) (Finset.Ico (k * D) ((k + 1) * D)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    rw [hIco, Finset.sum_union hdisj, mul_add, ih]
    have hchunk : ∑ n ∈ Finset.Ico (k * D) ((k + 1) * D),
          (pat ⟨n % D, Nat.mod_lt n hD⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
        (∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
          eUnit (((k * D : ℕ) : ℝ) * θ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun n hn ↦ ⟨n - k * D, by
          rw [Finset.mem_Ico, add_mul, one_mul] at hn; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          rw [Finset.mem_Ico] at hn₁ hn₂
          have hv := congrArg Fin.val heq; dsimp at hv; omega)
        (fun m _ ↦ ⟨k * D + m.val, Finset.mem_Ico.mpr ⟨by omega, by
          have := m.isLt; rw [add_mul, one_mul]; omega⟩, by ext; dsimp; omega⟩)
        (fun n hn ↦ by
          rw [Finset.mem_Ico, add_mul, one_mul] at hn
          have hmod : n % D = n - k * D := by
            conv_lhs => rw [← Nat.add_sub_of_le hn.1]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hidx : (⟨n % D, Nat.mod_lt n hD⟩ : Fin D) = ⟨n - k * D, by omega⟩ := Fin.ext hmod
          rw [hidx, mul_assoc, ← eUnit_add]; congr 2; rw [Nat.cast_sub hn.1]; ring)
    rw [hchunk]
    have hstep : (eUnit ((D : ℝ) * θ) - 1) * eUnit (((k * D : ℕ) : ℝ) * θ) =
        eUnit ((((k + 1) * D : ℕ) : ℝ) * θ) - eUnit (((k * D : ℕ) : ℝ) * θ) := by
      rw [sub_mul, one_mul, ← eUnit_add]; congr 2; push_cast; ring
    calc (∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
            (eUnit (((k * D : ℕ) : ℝ) * θ) - eUnit (((k₁ * D : ℕ) : ℝ) * θ)) +
          (eUnit ((D : ℝ) * θ) - 1) *
            ((∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
              eUnit (((k * D : ℕ) : ℝ) * θ))
        = (∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
            ((eUnit (((k * D : ℕ) : ℝ) * θ) - eUnit (((k₁ * D : ℕ) : ℝ) * θ)) +
              (eUnit ((D : ℝ) * θ) - 1) * eUnit (((k * D : ℕ) : ℝ) * θ)) := by ring
      _ = _ := by rw [hstep]; ring

/-- Lower bound on `trigZeroCount` of `Re(Q(e^{it}))` on `[0, 2π]` from zeros of
`2 sin(π D θ) Re(Q(e(θ)))` on `[0, 1]`. -/
theorem encard_trigZeroCount_ge_of_sin_mul_zeros {D : ℕ} (hD : 1 ≤ D) (Q : ℂ[X])
    {G : ℝ → ℝ} (hG : ∀ θ : ℝ, G θ = 2 * Real.sin (Real.pi * (D : ℝ) * θ) * (Q.eval (eUnit θ)).re)
    {C : ℕ} (hcnt : ((C + (D + 1) : ℕ) : ℕ∞) ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | G θ = 0}.encard) :
    ((C : ℕ) : ℕ∞) ≤
      trigZeroCount (fun t ↦ (Q.eval (Complex.exp ((t : ℂ) * Complex.I))).re) := by
  let Z_G : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | G θ = 0}
  let Z_sin : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | Real.sin (Real.pi * (D : ℝ) * θ) = 0}
  let Z_Q : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | (Q.eval (eUnit θ)).re = 0}
  have hsub : Z_G ⊆ Z_sin ∪ Z_Q := fun θ hθ ↦ by
    have hz := hθ.2; rw [hG θ, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with (h2 | hsin) | hq
    · norm_num at h2
    · exact Or.inl ⟨hθ.1, hsin⟩
    · exact Or.inr ⟨hθ.1, hq⟩
  have hsin_sub : Z_sin ⊆ ↑((Finset.range (D + 1)).image (fun k : ℕ ↦ (k : ℝ) / (D : ℝ))) := by
    intro θ hθ
    rcases Real.sin_eq_zero_iff.mp hθ.2 with ⟨m, hm⟩
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDθ : (D : ℝ) * θ = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hm0 : 0 ≤ m := by
      have hnn : (0 : ℝ) ≤ (m : ℝ) := by rw [← hDθ]; exact mul_nonneg (Nat.cast_nonneg D) hθ.1.1
      exact_mod_cast hnn
    have hmD : m ≤ (D : ℤ) := by
      have hle : (m : ℝ) ≤ (D : ℝ) := by
        rw [← hDθ]; simpa using mul_le_mul_of_nonneg_left hθ.1.2 (Nat.cast_nonneg D)
      exact_mod_cast hle
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨m.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hm_nat : (m.toNat : ℝ) = (m : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    rw [hm_nat, ← hDθ, mul_div_cancel_left₀ θ hDne]
  have hsin_card : Z_sin.encard ≤ ((D + 1 : ℕ) : ℕ∞) := by
    calc Z_sin.encard ≤ (↑((Finset.range (D + 1)).image
          (fun k : ℕ ↦ (k : ℝ) / (D : ℝ))) : Set ℝ).encard := encard_mono hsin_sub
      _ = (((Finset.range (D + 1)).image (fun k : ℕ ↦ (k : ℝ) / (D : ℝ))).card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((D + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_range (D + 1)).le
  have hZQ_ge : ((C : ℕ) : ℕ∞) ≤ Z_Q.encard := by
    have h1 : ((C + (D + 1) : ℕ) : ℕ∞) ≤ ((D + 1 : ℕ) : ℕ∞) + Z_Q.encard :=
      hcnt.trans ((encard_mono hsub).trans ((encard_union_le _ _).trans
        (add_le_add_left hsin_card _)))
    by_cases htop : Z_Q.encard = ⊤
    · rw [htop]; exact le_top
    · lift Z_Q.encard to ℕ using htop with m_cnt
      have hnat : C + (D + 1) ≤ (D + 1) + m_cnt := by exact_mod_cast h1
      exact_mod_cast (by omega : C ≤ m_cnt)
  rw [trigZeroCount_apply]
  let φ_scale : ℝ → ℝ := fun θ ↦ 2 * Real.pi * θ
  have hφ_inj : Function.Injective φ_scale :=
    mul_right_injective₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hφ_sub : φ_scale '' Z_Q ⊆ {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
      (Q.eval (Complex.exp ((t : ℂ) * Complex.I))).re = 0} := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨⟨by nlinarith [hθ.1.1, Real.pi_pos], by nlinarith [hθ.1.2, Real.pi_pos]⟩, ?_⟩
    have hexp : Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) = eUnit θ := by
      rw [eUnit_apply]; congr 1; push_cast; ring
    rw [hexp]; exact hθ.2
  calc ((C : ℕ) : ℕ∞) ≤ Z_Q.encard := hZQ_ge
    _ = (φ_scale '' Z_Q).encard := (hφ_inj.injOn.encard_image).symm
    _ ≤ _ := encard_mono hφ_sub

/-- Case A contradiction (`main.tex:445-456`): if `Q N` has bounded `trigZeroCount ≤ d_Q` along an
infinite set `S'` with even-period `D = 2 * M_D` odd-supported `{±1}` patterns `εFam`, and `εFam`
is NOT a single modulo-`D` antisymmetric pattern, then Proposition 1 yields a contradiction. -/
theorem odd_caseA_contradiction {d_Q l D M_D : ℕ} (hl1 : 1 ≤ l) (hD1 : 1 ≤ D)
    (hD_two_M : D = 2 * M_D) {S' : Set ℕ} (hS'_inf : S'.Infinite) (Q : ℕ → ℂ[X])
    (hQ_roots : ∀ N ∈ S',
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d_Q)
    {ρ : Fin (l + 1) → ℝ} (hρ_mono : StrictMono ρ) (hρ0 : ρ 0 = 0)
    (hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1)
    {εFam : Fin l → Fin D → ℤ} (hε_bdd : ∀ j m, εFam j m ∈ ({-1, 0, 1} : Finset ℤ))
    (hε_parity : ∀ (j : Fin l) (m : Fin D),
      (Odd m.val → εFam j m = 1 ∨ εFam j m = -1) ∧ (Even m.val → εFam j m = 0))
    {E : ℕ → ℂ[X]}
    (hQN : ∀ N ∈ S', Q N =
      ∑ j : Fin l,
        (∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
          C (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * X ^ n) + E N)
    (hE_card : Filter.Tendsto (fun N : ℕ ↦ ((E N).support.card : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S') (nhds 0))
    (hE_norm : ∀ N n, ‖(E N).coeff n‖ ≤ 2)
    (hnot_B : ¬ ((∀ j : Fin l, εFam j = εFam ⟨0, hl1⟩) ∧
      (∀ m : Fin D, εFam ⟨0, hl1⟩ m = -εFam ⟨0, hl1⟩ (oddModNeg hD1 m)))) :
    False := by
  let B_pat : (Fin D → ℤ) → ℝ → ℂ := fun pat θ ↦
    ∑ m : Fin D, (pat m : ℂ) * eUnit ((m.val : ℝ) * θ)
  have hnorm_sum : ∀ j : Fin l,
      ∑ r ∈ Finset.range D, ‖B_pat (εFam j) ((r : ℝ) / D)‖ ^ 2 = (D : ℝ) * (M_D : ℝ) := fun j ↦ by
    dsimp only [B_pat]
    rw [discrete_parseval_eUnit_int hD1 (εFam j), odd_pat_sq_sum_eq_half hD_two_M _ (hε_parity j)]
  have him_sum : ∀ j : Fin l,
      4 * ∑ r ∈ Finset.range D, ((B_pat (εFam j) ((r : ℝ) / D)).im) ^ 2 =
        (D : ℝ) * ∑ m : Fin D, ((εFam j m - εFam j (oddModNeg hD1 m) : ℤ) : ℝ) ^ 2 := fun j ↦ by
    let w_im : Fin D → ℤ := fun m ↦ εFam j m - εFam j (oddModNeg hD1 m)
    have him_pt : ∀ r ∈ Finset.range D,
        4 * ((B_pat (εFam j) ((r : ℝ) / D)).im) ^ 2 =
          ‖B_pat w_im ((r : ℝ) / D)‖ ^ 2 := fun r _ ↦ by
      have hconj_eq : B_pat (εFam j) ((r : ℝ) / D) -
          starRingEnd ℂ (B_pat (εFam j) ((r : ℝ) / D)) = B_pat w_im ((r : ℝ) / D) := by
        dsimp only [B_pat, w_im]; rw [map_sum]
        have hsum_neg : ∑ m : Fin D, starRingEnd ℂ
            ((εFam j m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))) =
            ∑ m : Fin D, (εFam j (oddModNeg hD1 m) : ℂ) *
              eUnit ((m.val : ℝ) * ((r : ℝ) / D)) := by
          refine Finset.sum_bij (fun m _ ↦ oddModNeg hD1 m)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun m₁ _ m₂ _ heq ↦ by
              have h := congrArg (oddModNeg hD1) heq
              simpa using h)
            (fun m _ ↦ ⟨oddModNeg hD1 m, Finset.mem_univ _, oddModNeg_involutive hD1 m⟩)
            (fun m _ ↦ by
              rw [oddModNeg_involutive hD1 m, map_mul, map_intCast, ← eUnit_neg]
              by_cases hm0 : m.val = 0
              · have hm_eq : m = ⟨0, hD1⟩ := Fin.ext hm0
                rw [hm_eq, (hε_parity j ⟨0, hD1⟩).2 ⟨0, rfl⟩]; simp
              · congr 1
                have hm_lt := m.isLt
                have hneg_val : (oddModNeg hD1 m).val = D - m.val := by
                  dsimp [oddModNeg]; exact Nat.mod_eq_of_lt (by omega)
                rw [hneg_val, Nat.cast_sub hm_lt.le]
                have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hdiff : ((D : ℝ) - (m.val : ℝ)) * ((r : ℝ) / (D : ℝ)) =
                    -((m.val : ℝ) * ((r : ℝ) / (D : ℝ))) + ((r : ℤ) : ℝ) := by
                  push_cast; field_simp [hDne]; ring
                rw [hdiff, eUnit_add, eUnit_int, mul_one])
        rw [hsum_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
      have hsub_im : B_pat (εFam j) ((r : ℝ) / D) -
          starRingEnd ℂ (B_pat (εFam j) ((r : ℝ) / D)) =
          2 * Complex.I * ((B_pat (εFam j) ((r : ℝ) / D)).im : ℂ) := by
        rw [Complex.sub_conj]; push_cast; ring
      have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hconj_eq.symm.trans hsub_im)
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs] at hn
      linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl him_pt]
    exact discrete_parseval_eUnit_int hD1 w_im
  have hw_im_le : ∀ j : Fin l, ∀ m : Fin D,
      ((εFam j m - εFam j (oddModNeg hD1 m) : ℤ) : ℝ) ^ 2 ≤
        if Odd m.val then 4 else 0 := fun j m ↦ by
    rcases Nat.even_or_odd m.val with ⟨u, hu⟩ | ⟨u, hu⟩
    · simp only [Nat.not_odd_iff_even.mpr ⟨u, hu⟩, ↓reduceIte]
      have he1 := (hε_parity j m).2 ⟨u, hu⟩
      have he2 : Even (oddModNeg hD1 m).val := by
        dsimp [oddModNeg]
        by_cases hm0 : m.val = 0
        · simp [hm0]
        · have := m.isLt; rw [Nat.mod_eq_of_lt (by omega)]
          exact ⟨M_D - u, by omega⟩
      rw [he1, (hε_parity j (oddModNeg hD1 m)).2 he2]; norm_num
    · simp only [show Odd m.val from ⟨u, hu⟩, ↓reduceIte]
      have ho2 : Odd (oddModNeg hD1 m).val := by
        dsimp [oddModNeg]
        have := m.isLt; rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨M_D - 1 - u, by omega⟩
      rcases (hε_parity j m).1 ⟨u, hu⟩ with h1 | h1 <;>
        rcases (hε_parity j (oddModNeg hD1 m)).1 ho2 with h2 | h2 <;>
          (rw [h1, h2]; norm_num)
  have hsum_odd_four : ∑ m : Fin D, (if Odd m.val then (4 : ℝ) else 0) = 4 * (M_D : ℝ) := by
    have heq : ∀ m : Fin D, (if Odd m.val then (4 : ℝ) else 0) =
        4 * ((εFam ⟨0, hl1⟩ m : ℝ) ^ 2) := fun m ↦ by
      rcases Nat.even_or_odd m.val with hev | hodd
      · simp [Nat.not_odd_iff_even.mpr hev, (hε_parity ⟨0, hl1⟩ m).2 hev]
      · simp only [hodd, ↓reduceIte]
        rcases (hε_parity ⟨0, hl1⟩ m).1 hodd with h1 | h1 <;> simp [h1]
    simp_rw [heq, ← Finset.mul_sum, odd_pat_sq_sum_eq_half hD_two_M _ (hε_parity ⟨0, hl1⟩)]
  have hm_prop1 : ∃ m : ℤ,
      ‖B_pat (εFam ⟨l - 1, by omega⟩) ((m : ℝ) / D)‖ ≥
        |(B_pat (εFam ⟨0, by omega⟩) ((m : ℝ) / D)).im| ∧
      (‖B_pat (εFam ⟨l - 1, by omega⟩) ((m : ℝ) / D)‖ =
          |(B_pat (εFam ⟨0, by omega⟩) ((m : ℝ) / D)).im| →
        ∃ j : Fin l, ∃ hj : j.val + 1 < l,
          B_pat (εFam ⟨j.val + 1, hj⟩) ((m : ℝ) / D) ≠ B_pat (εFam j) ((m : ℝ) / D)) := by
    have him_le : ∑ r ∈ Finset.range D, ((B_pat (εFam ⟨0, by omega⟩) ((r : ℝ) / D)).im) ^ 2 ≤
        (D : ℝ) * (M_D : ℝ) := by
      have h1 := him_sum ⟨0, by omega⟩
      have h2 : ∑ m : Fin D,
          ((εFam ⟨0, by omega⟩ m - εFam ⟨0, by omega⟩ (oddModNeg hD1 m) : ℤ) : ℝ) ^ 2 ≤
          4 * (M_D : ℝ) :=
        (Finset.sum_le_sum fun m _ ↦ hw_im_le ⟨0, by omega⟩ m).trans_eq hsum_odd_four
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) D)
      linarith
    by_cases hex_strict : ∃ r₀ ∈ Finset.range D,
        |(B_pat (εFam ⟨0, by omega⟩) ((r₀ : ℝ) / D)).im| <
          ‖B_pat (εFam ⟨l - 1, by omega⟩) ((r₀ : ℝ) / D)‖
    · rcases hex_strict with ⟨r₀, _, hr₀⟩
      exact ⟨(r₀ : ℤ), by simpa using hr₀.le, fun heq ↦ by
        exfalso; simp only [Int.cast_natCast] at heq; linarith⟩
    · push Not at hex_strict
      have heq_each : ∀ r ∈ Finset.range D,
          ‖B_pat (εFam ⟨l - 1, by omega⟩) ((r : ℝ) / D)‖ =
            |(B_pat (εFam ⟨0, by omega⟩) ((r : ℝ) / D)).im| := by
        intro r hr
        have hsq_le : ∀ r' ∈ Finset.range D,
            ‖B_pat (εFam ⟨l - 1, by omega⟩) ((r' : ℝ) / D)‖ ^ 2 ≤
              ((B_pat (εFam ⟨0, by omega⟩) ((r' : ℝ) / D)).im) ^ 2 := fun r' hr' ↦ by
          rw [← sq_abs ((B_pat (εFam ⟨0, by omega⟩) ((r' : ℝ) / D)).im)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hex_strict r' hr') 2
        by_contra hne
        have hlt := lt_of_le_of_ne (hex_strict r hr) hne
        have hsq_lt : ‖B_pat (εFam ⟨l - 1, by omega⟩) ((r : ℝ) / D)‖ ^ 2 <
            ((B_pat (εFam ⟨0, by omega⟩) ((r : ℝ) / D)).im) ^ 2 := by
          rw [← sq_abs ((B_pat (εFam ⟨0, by omega⟩) ((r : ℝ) / D)).im)]
          exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
        have hsum_lt := Finset.sum_lt_sum hsq_le ⟨r, hr, hsq_lt⟩
        rw [hnorm_sum ⟨l - 1, by omega⟩] at hsum_lt
        linarith
      have him_eq_tot : ∑ r ∈ Finset.range D,
          ((B_pat (εFam ⟨0, by omega⟩) ((r : ℝ) / D)).im) ^ 2 = (D : ℝ) * (M_D : ℝ) := by
        rw [← hnorm_sum ⟨l - 1, by omega⟩]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [heq_each r hr, sq_abs]
      have hanti0 : ∀ m : Fin D, εFam ⟨0, hl1⟩ m = -εFam ⟨0, hl1⟩ (oddModNeg hD1 m) := by
        intro m
        have h1 := him_sum ⟨0, hl1⟩
        rw [him_eq_tot] at h1
        have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
        have hsum_w : ∑ m' : Fin D,
            ((εFam ⟨0, hl1⟩ m' - εFam ⟨0, hl1⟩ (oddModNeg hD1 m') : ℤ) : ℝ) ^ 2 = 4 * (M_D : ℝ) :=
          mul_left_cancel₀ hDposR.ne' (by linarith)
        have hpt_eq : ((εFam ⟨0, hl1⟩ m - εFam ⟨0, hl1⟩ (oddModNeg hD1 m) : ℤ) : ℝ) ^ 2 =
            if Odd m.val then 4 else 0 := by
          by_contra hne_m
          have hlt_m := lt_of_le_of_ne (hw_im_le ⟨0, hl1⟩ m) hne_m
          have hsum_lt := Finset.sum_lt_sum (fun m' _ ↦ hw_im_le ⟨0, hl1⟩ m')
            ⟨m, Finset.mem_univ m, hlt_m⟩
          rw [hsum_w, hsum_odd_four] at hsum_lt; exact lt_irrefl _ hsum_lt
        rcases Nat.even_or_odd m.val with ⟨u, hu⟩ | ⟨u, hu⟩
        · have he1 := (hε_parity ⟨0, hl1⟩ m).2 ⟨u, hu⟩
          have he2 : Even (oddModNeg hD1 m).val := by
            dsimp [oddModNeg]
            by_cases hm0 : m.val = 0
            · simp [hm0]
            · have := m.isLt; rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨M_D - u, by omega⟩
          rw [he1, (hε_parity ⟨0, hl1⟩ (oddModNeg hD1 m)).2 he2]; ring
        · simp only [show Odd m.val from ⟨u, hu⟩, ↓reduceIte] at hpt_eq
          have hsq4 : (εFam ⟨0, hl1⟩ m - εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2 = 4 := by
            exact_mod_cast hpt_eq
          have ho2 : Odd (oddModNeg hD1 m).val := by
            dsimp [oddModNeg]
            have := m.isLt; rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨M_D - 1 - u, by omega⟩
          have ha2 : (εFam ⟨0, hl1⟩ m) ^ 2 = 1 := by
            rcases (hε_parity ⟨0, hl1⟩ m).1 ⟨u, hu⟩ with h | h <;> simp [h]
          have hb2 : (εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2 = 1 := by
            rcases (hε_parity ⟨0, hl1⟩ (oddModNeg hD1 m)).1 ho2 with h | h <;> simp [h]
          have hsum_sq : (εFam ⟨0, hl1⟩ m + εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2 = 0 := by
            calc (εFam ⟨0, hl1⟩ m + εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2
                = 2 * (εFam ⟨0, hl1⟩ m) ^ 2 + 2 * (εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2 -
                    (εFam ⟨0, hl1⟩ m - εFam ⟨0, hl1⟩ (oddModNeg hD1 m)) ^ 2 := by ring
              _ = 0 := by rw [ha2, hb2, hsq4]; norm_num
          have hsum0 : εFam ⟨0, hl1⟩ m + εFam ⟨0, hl1⟩ (oddModNeg hD1 m) = 0 :=
            mul_self_eq_zero.mp (by simpa [sq] using hsum_sq)
          omega
      have hnot_all : ¬ ∀ j : Fin l, εFam j = εFam ⟨0, hl1⟩ := fun hall ↦ hnot_B ⟨hall, hanti0⟩
      have hex_adj : ∃ j : Fin l, ∃ hj : j.val + 1 < l, εFam ⟨j.val + 1, hj⟩ ≠ εFam j := by
        by_contra! hadj; apply hnot_all; intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih => exact (hadj ⟨k, by omega⟩ hk).trans (ih (by omega))
      rcases hex_adj with ⟨j₀, hj₀, hne_pat⟩
      have hex_m : ∃ m₀ : Fin D, εFam ⟨j₀.val + 1, hj₀⟩ m₀ ≠ εFam j₀ m₀ := by
        by_contra! hall; exact hne_pat (funext hall)
      rcases hex_m with ⟨m₀, hm₀_ne⟩
      let w_diff : Fin D → ℤ := fun m ↦ εFam ⟨j₀.val + 1, hj₀⟩ m - εFam j₀ m
      have hpos_diff : 0 < ∑ r ∈ Finset.range D, ‖B_pat w_diff ((r : ℝ) / D)‖ ^ 2 := by
        dsimp only [B_pat]
        rw [discrete_parseval_eUnit_int hD1 w_diff]
        have h1 : (1 : ℝ) ≤ ((w_diff m₀ : ℝ) ^ 2) := by
          have hnz : w_diff m₀ ≠ 0 := sub_ne_zero.mpr hm₀_ne
          have hsq1 : (1 : ℤ) ≤ (w_diff m₀) ^ 2 := by nlinarith [mul_self_pos.mpr hnz]
          exact_mod_cast hsq1
        have hsum_ge : (1 : ℝ) ≤ ∑ m : Fin D, ((w_diff m : ℝ) ^ 2) :=
          h1.trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg (w_diff m : ℝ)) (Finset.mem_univ m₀))
        have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
        positivity
      have hex_r : ∃ r₀ ∈ Finset.range D,
          B_pat (εFam ⟨j₀.val + 1, hj₀⟩) ((r₀ : ℝ) / D) ≠ B_pat (εFam j₀) ((r₀ : ℝ) / D) := by
        by_contra! hall_eq
        have hzero : ∑ r ∈ Finset.range D, ‖B_pat w_diff ((r : ℝ) / D)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hsub_eq : B_pat w_diff ((r : ℝ) / D) =
              B_pat (εFam ⟨j₀.val + 1, hj₀⟩) ((r : ℝ) / D) - B_pat (εFam j₀) ((r : ℝ) / D) := by
            dsimp only [B_pat, w_diff]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
          rw [hsub_eq, hall_eq r ‹_›, sub_self, norm_zero, zero_pow two_ne_zero]
        linarith
      rcases hex_r with ⟨r₀, hr₀_rng, hr₀_ne⟩
      exact ⟨(r₀ : ℤ), by simpa using (heq_each r₀ hr₀_rng).ge,
        fun _ ↦ ⟨j₀, hj₀, by simpa using hr₀_ne⟩⟩
  -- Apply `prop1` with `C = d_Q + 1`
  let cB : Fin l → ℤ → ℂ := fun j k ↦
    if hk : 0 ≤ k ∧ k < (D : ℤ) then (εFam j ⟨k.toNat, by omega⟩ : ℂ) else 0
  let RB : Finset ℂ := {-1, 0, 1}
  have hcB_mem : ∀ j k, Int.natAbs k ≤ D → cB j k ∈ RB := fun j k _ ↦ by
    dsimp only [cB, RB]; split_ifs with hk
    · have hm_mem := hε_bdd j ⟨k.toNat, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
      rcases hm_mem with h | h | h <;> simp [h]
    · simp
  let B : Fin l → ℝ → ℂ := fun j θ ↦ ∑ k ∈ Finset.Icc (-(D : ℤ)) D, cB j k * eUnit ((k : ℝ) * θ)
  have hB_eq : ∀ j θ, B j θ = B_pat (εFam j) θ := fun j θ ↦ by
    dsimp only [B, B_pat]
    have hsub : Finset.Ico (0 : ℤ) (D : ℤ) ⊆ Finset.Icc (-(D : ℤ)) D := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub (fun k _ hnot ↦ by rw [Finset.mem_Ico] at hnot; simp [cB, hnot])]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.toNat, by rw [Finset.mem_Ico] at hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_Ico] at hk₁ hk₂; have hv := congrArg Fin.val heq; dsimp at hv; omega)
      (fun r _ ↦ ⟨(r.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩,
        by ext; simp⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; simp only [cB, hk.1, hk.2, and_self, ↓reduceDIte]
        rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.1]])
  have hm_cB : ∃ m : ℤ,
      ‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ ≥ |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| ∧
      (‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ = |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| →
        ∃ j : Fin l, ∃ hj : j.val + 1 < l,
          B ⟨j.val + 1, hj⟩ ((m : ℝ) / D) ≠ B j ((m : ℝ) / D)) := by
    simp_rw [hB_eq]; exact hm_prop1
  let C : ℕ := d_Q + 1
  have hC1 : 1 ≤ C := by omega
  obtain ⟨c₀, hc₀_pos, hprop1⟩ := prop1 hl1 hD1 RB ρ hρ_mono hρ0 hρl cB hcB_mem hm_cB C hC1
  have h_inv_lim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S') (nhds 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
      ).mono_left inf_le_left
  let K_bdry : ℝ := (l : ℝ) * (2 * (D : ℝ) + 1)
  have hE_small : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S',
      ((E N).support.card : ℝ) * 2 + K_bdry < c₀ * (N : ℝ) / 2 := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ (((E N).support.card : ℝ) * 2 + K_bdry) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
      have h1 := (hE_card.mul_const 2).add (h_inv_lim.const_mul K_bdry)
      simp only [zero_mul, mul_zero, add_zero] at h1
      exact h1.congr' (Filter.Eventually.of_forall fun N ↦ by ring)
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hc₀_pos)),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have := (div_lt_iff₀ hNpos).mp hlt; linarith
  have hr_ord : ∀ᶠ N in Filter.atTop, ∀ j : Fin l,
      prop1BlockEnd D ρ N j.castSucc ≤ prop1BlockEnd D ρ N j.succ := by
    rw [Filter.eventually_all]; intro j
    have hgap : 0 < ρ j.succ - ρ j.castSucc :=
      sub_pos.mpr (hρ_mono (Fin.lt_def.mpr (by dsimp; omega)))
    have h1 := ((tendsto_prop1BlockEnd_div hD1 hρ0 hρ_mono j.succ).sub
      (tendsto_prop1BlockEnd_div hD1 hρ0 hρ_mono j.castSucc)).eventually (lt_mem_nhds hgap)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hnat_lt : prop1BlockEnd D ρ N j.castSucc < prop1BlockEnd D ρ N j.succ := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).mp (by linarith :
        (prop1BlockEnd D ρ N j.castSucc : ℝ) / (N : ℝ) <
          (prop1BlockEnd D ρ N j.succ : ℝ) / (N : ℝ))
    exact hnat_lt.le
  have hev_S' : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', N ∈ S' :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  rcases (neBot_inf_princ hS'_inf).nonempty_of_mem
      (hE_small.and ((hprop1.filter_mono inf_le_left).and
        ((hr_ord.filter_mono inf_le_left).and ((Filter.Eventually.filter_mono inf_le_left
          (Filter.eventually_ge_atTop 1)).and hev_S')))) with
    ⟨N, hEN, hoscN, hrN, hN1, hNS'⟩
  let r := prop1BlockEnd D ρ N
  let fN : ℝ → ℝ := fun θ ↦ ((∑ j : Fin l, B j θ *
    (eUnit ((r j.succ : ℝ) * θ) - eUnit ((r j.castSucc : ℝ) * θ))) /
      (eUnit ((D : ℝ) * θ) - 1)).re
  rcases (oscillatesOn_iff _ _ _ _ _ _).mp hoscN with ⟨θ, hθ_mono, hθ_mem, hθ_val⟩
  have hQ_approx : ∀ θ₀ : ℝ, eUnit ((D : ℝ) * θ₀) - 1 ≠ 0 →
      |((Q N).eval (eUnit θ₀)).re - fN θ₀| < c₀ * (N : ℝ) / 2 := fun θ₀ hden ↦ by
    have heval_Q : (Q N).eval (eUnit θ₀) =
        (∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
          (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)) +
        (E N).eval (eUnit θ₀) := by
      have hq := congrArg (fun P : ℂ[X] ↦ P.eval (eUnit θ₀)) (hQN N hNS')
      rw [eval_add, eval_finset_sum_c] at hq; rw [hq]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [eval_finset_sum_c]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      congr 1; rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]
      congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    have hE_bd : ‖(E N).eval (eUnit θ₀)‖ ≤ ((E N).support.card : ℝ) * 2 := by
      rw [eval_eq_sum]; refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (E N).support, ‖(E N).coeff n * eUnit θ₀ ^ n‖
          ≤ ∑ _n ∈ (E N).support, (2 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_pow, norm_eUnit, one_pow, mul_one]; exact hE_norm N n
        _ = ((E N).support.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    let Q_Ico : ℂ := ∑ j : Fin l, ∑ n ∈ Finset.Ico (r j.castSucc) (r j.succ),
      (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)
    have hQ_Ico_eq : Q_Ico = (∑ j : Fin l, B j θ₀ *
        (eUnit ((r j.succ : ℝ) * θ₀) - eUnit ((r j.castSucc : ℝ) * θ₀))) /
          (eUnit ((D : ℝ) * θ₀) - 1) := by
      dsimp only [Q_Ico]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases prop1BlockEnd_dvd D ρ N j.castSucc with ⟨k₁, hk₁⟩
      rcases prop1BlockEnd_dvd D ρ N j.succ with ⟨k₂, hk₂⟩
      have hk_le : k₁ ≤ k₂ :=
        Nat.le_of_mul_le_mul_left (by have := hrN j; rwa [hk₁, hk₂] at this) hD1
      have hrew : Finset.Ico (r j.castSucc) (r j.succ) = Finset.Ico (k₁ * D) (k₂ * D) := by
        dsimp only [r]; rw [hk₁, hk₂, mul_comm D k₁, mul_comm D k₂]
      have hB_sum : B j θ₀ = ∑ m : Fin D, (εFam j m : ℂ) * eUnit ((m.val : ℝ) * θ₀) := hB_eq j θ₀
      rw [hrew, geom_block_eval_eq D hD1 (εFam j) θ₀ hden k₁ k₂ hk_le, ← hB_sum]
      have hr₁ : ((k₁ * D : ℕ) : ℝ) = (r j.castSucc : ℝ) := by dsimp only [r]; rw [hk₁, mul_comm]
      have hr₂ : ((k₂ * D : ℕ) : ℝ) = (r j.succ : ℝ) := by dsimp only [r]; rw [hk₂, mul_comm]
      rw [hr₁, hr₂]
    have hdiff_bd : ‖(∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊
          ⌈ρ j.succ * (N : ℝ)⌉₊,
          (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)) - Q_Ico‖ ≤ K_bdry := by
      dsimp only [Q_Ico]; rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ j : Fin l,
          ‖(∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
              (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)) -
            ∑ n ∈ Finset.Ico (r j.castSucc) (r j.succ),
              (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)‖ ≤
            2 * (D : ℝ) + 1 := fun j ↦ by
        let A := Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊
        let Bs := Finset.Ico (r j.castSucc) (r j.succ)
        let g : ℕ → ℂ := fun n ↦ (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)
        have hg_le : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
          dsimp only [g]; rw [norm_mul, norm_eUnit, mul_one]
          have hm_mem := hε_bdd j ⟨n % D, Nat.mod_lt n hD1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
          rcases hm_mem with h | h | h <;> simp [h]
        have hA := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := Bs)) (f := g)
        have hB' := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := Bs)) (f := g)
        rw [Finset.sdiff_inter_self_left] at hA; rw [Finset.sdiff_inter_self_right] at hB'
        rw [show (∑ n ∈ A, g n) - ∑ n ∈ Bs, g n = (∑ n ∈ A \ Bs, g n) - ∑ n ∈ Bs \ A, g n by
          rw [← hA, ← hB']; ring]
        have hc := card_sdiff_Ioo_Ico_le hD1 hρ0 N j
        have h1 : ‖∑ n ∈ A \ Bs, g n‖ ≤ ((A \ Bs).card : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hg_le n).trans_eq (by simp))
        have h2 : ‖∑ n ∈ Bs \ A, g n‖ ≤ ((Bs \ A).card : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hg_le n).trans_eq (by simp))
        calc ‖(∑ n ∈ A \ Bs, g n) - ∑ n ∈ Bs \ A, g n‖
            ≤ ‖∑ n ∈ A \ Bs, g n‖ + ‖∑ n ∈ Bs \ A, g n‖ := norm_sub_le _ _
          _ ≤ (((A \ Bs).card + (Bs \ A).card : ℕ) : ℝ) := by push_cast; linarith
          _ ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hc
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_bdry]
      linarith
    have hsf : fN θ₀ = Q_Ico.re := by dsimp only [fN]; rw [hQ_Ico_eq]
    rw [hsf, ← Complex.sub_re]
    calc |((Q N).eval (eUnit θ₀) - Q_Ico).re|
        ≤ ‖(Q N).eval (eUnit θ₀) - Q_Ico‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
            (εFam j ⟨n % D, Nat.mod_lt n hD1⟩ : ℂ) * eUnit ((n : ℝ) * θ₀)) - Q_Ico‖ +
          ‖(E N).eval (eUnit θ₀)‖ := by rw [heval_Q, add_sub_right_comm]; exact norm_add_le _ _
      _ < c₀ * (N : ℝ) / 2 := by linarith
  have hden_nz : ∀ i : Fin (2 * C), eUnit ((D : ℝ) * θ i) - 1 ≠ 0 := fun i hden ↦ by
    have hfz : fN (θ i) = 0 := by dsimp only [fN]; rw [hden, div_zero, Complex.zero_re]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hidx : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv := (hθ_val ⟨k, by omega⟩).1; rw [← hidx] at hv
      change fN (θ i) = -c₀ * (N : ℝ) at hv; nlinarith
    · have hidx : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv := (hθ_val ⟨k, by omega⟩).2; rw [← hidx] at hv
      change fN (θ i) = c₀ * (N : ℝ) at hv; nlinarith
  let g_re : ℝ → ℝ := fun t ↦ ((Q N).eval (Complex.exp ((t : ℂ) * Complex.I))).re
  have hg_cont : ContinuousOn g_re (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (Complex.continuous_re.comp ((Q N).continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
  let β : Fin (2 * C) → ℝ := fun i ↦ 2 * Real.pi * θ i
  have hβ_mono : StrictMono β := fun i₁ i₂ hi ↦ mul_lt_mul_of_pos_left (hθ_mono hi) (by positivity)
  have hβ_mem : ∀ i : Fin (2 * C), β i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun i ↦
    ⟨mul_nonneg (by positivity) (hθ_mem i).1, by nlinarith [(hθ_mem i).2, Real.pi_pos]⟩
  have hβ_alt : ∀ j : Fin C,
      g_re (β ⟨2 * j.val, by omega⟩) ≤ -(c₀ * (N : ℝ) / 2) ∧
      c₀ * (N : ℝ) / 2 ≤ g_re (β ⟨2 * j.val + 1, by omega⟩) := fun j ↦ by
    have hg_eq : ∀ i : Fin (2 * C), g_re (β i) = ((Q N).eval (eUnit (θ i))).re := fun i ↦ by
      dsimp only [g_re, β]; congr 2; rw [eUnit_apply]; congr 1; push_cast; ring
    constructor
    · let i0 : Fin (2 * C) := ⟨2 * j.val, by omega⟩
      rw [hg_eq i0]; have happrox := hQ_approx (θ i0) (hden_nz i0)
      have hv0 : fN (θ i0) = -c₀ * (N : ℝ) := (hθ_val j).1
      rw [hv0] at happrox; linarith [(abs_lt.mp happrox).2]
    · let i1 : Fin (2 * C) := ⟨2 * j.val + 1, by omega⟩
      rw [hg_eq i1]; have happrox := hQ_approx (θ i1) (hden_nz i1)
      have hv1 : fN (θ i1) = c₀ * (N : ℝ) := (hθ_val j).2
      rw [hv1] at happrox; linarith [(abs_lt.mp happrox).1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hamp : 0 < c₀ * (N : ℝ) / 2 := by positivity
  have hosc_g := oscillatesOn_of_alt_bounds (by linarith : -(c₀ * (N : ℝ) / 2) < c₀ * (N : ℝ) / 2)
    hg_cont hβ_mono hβ_mem hβ_alt
  have hroots_ge := hosc_g.encard_roots_ge hg_cont (by linarith) hamp hC1
  rw [← trigZeroCount_apply] at hroots_ge
  have hle_nat : 2 * C - 1 ≤ d_Q := ENat.natCast_le_natCast.mp (hroots_ge.trans (hQ_roots N hNS'))
  omega

end

end Papers.arxiv_2312_04454
