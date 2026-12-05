module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Brookes, Victoria Gould, Nik
   Ruskuc, "Coherency properties for monoids of transformations and partitions",
   arXiv:2312.13665, https://arxiv.org/abs/2312.13665, DOI: https://doi.org/10.1112/mtk.70005.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13665.PresentedMonoidP
public import Papers.arxiv_2312_13665.WeakCoherency

/-!
# Right Annihilator Congruences and Non-Coherency Barriers

Formalizes the second half of Section 4 of Brookes, Gould, and
Ruškuc (arXiv:2312.13665):
- Explicit characterization and infinite generating set of the right annihilator congruence
  $r(e \langle (1, g) \rangle)$ (`rightAnnCong_rightConGen_one_g`,
  `\ref{lem:gen set annihilator}`).
- Strict ascending chain $\langle Y_n \rangle \neq \langle Y_{n+1} \rangle$ of finitely generated
  approximants (`ySet_rightConGen_ne_succ`, `\ref{thm:tauN neq tauN+}`).
- Non-coherency criterion under `(NC1)`–`(NC4)` (`not_isRightCoherent_and_not_isLeftCoherent_of_nc`,
  `\ref{thm:helptheorem}`) and non-coherency of any monoid embedding $P(g, h, e)$
  (`not_isRightCoherent_and_not_isLeftCoherent_of_emb_presentedP`, `\ref{cor:Pforbid}`).

## Source correspondence

- `main.tex`:
  - Lemma `\label{lem:gen set annihilator}`: `annGenSet`, `rightAnnCong_rightConGen_one_g`
  - Proposition `\label{thm:tauN neq tauN+}`: `ySet`, `ySet_rightConGen_ne_succ`
  - Theorem `\label{thm:helptheorem}`: `not_isRightCoherent_and_not_isLeftCoherent_of_nc`
  - Corollary `\label{cor:Pforbid}`: `not_isRightCoherent_and_not_isLeftCoherent_of_emb_presentedP`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13665

open Semigroup

/-! ### 1. Algebraic Identities for `(NC1)`–`(NC2)` Triples -/

section NCAlgebra

variable {S : Type*} [Monoid S] {g h e : S}

private lemma g_pow_mul_h_pow_eq_mul_pow (hcomm : h * g = g * h) (k : ℕ) :
    g ^ k * h ^ k = (g * h) ^ k :=
  (Commute.mul_pow hcomm.symm k).symm

private lemma h_pow_mul_g_pow_eq_mul_pow (hcomm : h * g = g * h) (k : ℕ) :
    h ^ k * g ^ k = (h * g) ^ k :=
  (Commute.mul_pow hcomm k).symm

private lemma g_pow_mul_h_pow_mul_e (hcomm : h * g = g * h) (hnc1 : h * g * e = e ∧ e * g * h = e)
    (k : ℕ) : g ^ k * h ^ k * e = e := by
  rw [g_pow_mul_h_pow_eq_mul_pow hcomm, ← hcomm]
  induction k with
  | zero => simp
  | succ k ih =>
    calc (h * g) ^ (k + 1) * e = (h * g) ^ k * ((h * g) * e) := by rw [pow_succ, mul_assoc]
      _ = (h * g) ^ k * e := by rw [hnc1.1]
      _ = e := ih

private lemma h_pow_mul_g_pow_mul_e (hcomm : h * g = g * h) (hnc1 : h * g * e = e ∧ e * g * h = e)
    (k : ℕ) : h ^ k * g ^ k * e = e := by
  rw [h_pow_mul_g_pow_eq_mul_pow hcomm, hcomm, ← g_pow_mul_h_pow_eq_mul_pow hcomm]
  exact g_pow_mul_h_pow_mul_e hcomm hnc1 k

private lemma e_mul_g_pow_mul_h_pow (hcomm : h * g = g * h) (hnc1 : h * g * e = e ∧ e * g * h = e)
    (k : ℕ) : e * g ^ k * h ^ k = e := by
  rw [mul_assoc, g_pow_mul_h_pow_eq_mul_pow hcomm]
  induction k with
  | zero => simp
  | succ k ih =>
    calc e * (g * h) ^ (k + 1) = (e * (g * h) ^ k) * (g * h) := by rw [pow_succ, ← mul_assoc]
      _ = e * (g * h) := by rw [ih]
      _ = e := by rw [← mul_assoc, hnc1.2]

private lemma e_mul_h_pow_mul_g_pow (hcomm : h * g = g * h) (hnc1 : h * g * e = e ∧ e * g * h = e)
    (k : ℕ) : e * h ^ k * g ^ k = e := by
  rw [mul_assoc, h_pow_mul_g_pow_eq_mul_pow hcomm, hcomm,
    ← g_pow_mul_h_pow_eq_mul_pow hcomm, ← mul_assoc]
  exact e_mul_g_pow_mul_h_pow hcomm hnc1 k

private lemma g_pow_mul_h_pow_mul_g (hghg : g * h * g = g) (hcomm : h * g = g * h) (m : ℕ) :
    g ^ m * h ^ m * g = g := by
  rw [g_pow_mul_h_pow_eq_mul_pow hcomm]
  induction m with
  | zero => simp
  | succ m ih =>
    calc (g * h) ^ (m + 1) * g = (g * h) ^ m * (g * h * g) := by rw [pow_succ, mul_assoc]
      _ = (g * h) ^ m * g := by rw [hghg]
      _ = g := ih

private lemma g_pow_mul_h_pow_mul_g_pow (hghg : g * h * g = g) (hcomm : h * g = g * h) (m k : ℕ) :
    g ^ m * h ^ m * g ^ (k + 1) = g ^ (k + 1) := by
  rw [pow_succ', ← mul_assoc, g_pow_mul_h_pow_mul_g hghg hcomm m]

private lemma h_pow_mul_g_pow_mul_h_pow (hhgh : h * g * h = h) (hcomm : h * g = g * h) (m k : ℕ) :
    h ^ m * g ^ m * h ^ (k + 1) = h ^ (k + 1) :=
  g_pow_mul_h_pow_mul_g_pow hhgh hcomm.symm m k

private lemma g_pow_mul_h_pow_mul_h_pow (hhgh : h * g * h = h) (hcomm : h * g = g * h) (m k : ℕ) :
    g ^ m * h ^ m * h ^ (k + 1) = h ^ (k + 1) := by
  rw [g_pow_mul_h_pow_eq_mul_pow hcomm, ← hcomm, ← h_pow_mul_g_pow_eq_mul_pow hcomm]
  exact h_pow_mul_g_pow_mul_h_pow hhgh hcomm m k

private lemma h_pow_mul_g_pow_mul_g_pow (hghg : g * h * g = g) (hcomm : h * g = g * h) (m k : ℕ) :
    h ^ m * g ^ m * g ^ (k + 1) = g ^ (k + 1) := by
  rw [h_pow_mul_g_pow_eq_mul_pow hcomm, hcomm, ← g_pow_mul_h_pow_eq_mul_pow hcomm]
  exact g_pow_mul_h_pow_mul_g_pow hghg hcomm m k

private lemma conjPos_isIdempotent (hcomm : h * g = g * h)
    (hnc1 : h * g * e = e ∧ e * g * h = e) (hidem : IsIdempotentElem e) (k : ℕ) :
    IsIdempotentElem (g ^ (k + 1) * e * h ^ (k + 1)) := by
  unfold IsIdempotentElem
  calc (g ^ (k + 1) * e * h ^ (k + 1)) * (g ^ (k + 1) * e * h ^ (k + 1))
      = g ^ (k + 1) * (e * (h ^ (k + 1) * g ^ (k + 1) * e)) * h ^ (k + 1) := by
          simp only [mul_assoc]
    _ = g ^ (k + 1) * (e * e) * h ^ (k + 1) := by rw [h_pow_mul_g_pow_mul_e hcomm hnc1]
    _ = g ^ (k + 1) * e * h ^ (k + 1) := by rw [hidem.eq]

private lemma conjNeg_isIdempotent (hcomm : h * g = g * h)
    (hnc1 : h * g * e = e ∧ e * g * h = e) (hidem : IsIdempotentElem e) (k : ℕ) :
    IsIdempotentElem (h ^ (k + 1) * e * g ^ (k + 1)) :=
  conjPos_isIdempotent hcomm.symm
    ⟨by rw [← hcomm]; exact hnc1.1, by rw [mul_assoc, hcomm, ← mul_assoc]; exact hnc1.2⟩ hidem k

private lemma conjPos_comm_conjPos (hcomm : h * g = g * h)
    (hnc1 : h * g * e = e ∧ e * g * h = e)
    (hnc2 : ∀ n : ℕ,
      e * (g ^ (n + 1) * e * h ^ (n + 1)) = (g ^ (n + 1) * e * h ^ (n + 1)) * e ∧
      e * (h ^ (n + 1) * e * g ^ (n + 1)) = (h ^ (n + 1) * e * g ^ (n + 1)) * e)
    (m n : ℕ) :
    (g ^ (m + 1) * e * h ^ (m + 1)) * (g ^ (n + 1) * e * h ^ (n + 1)) =
      (g ^ (n + 1) * e * h ^ (n + 1)) * (g ^ (m + 1) * e * h ^ (m + 1)) := by
  suffices hlt : ∀ a b : ℕ, a < b →
      (g ^ (a + 1) * e * h ^ (a + 1)) * (g ^ (b + 1) * e * h ^ (b + 1)) =
        (g ^ (b + 1) * e * h ^ (b + 1)) * (g ^ (a + 1) * e * h ^ (a + 1)) by
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact hlt m n hmn
    · rfl
    · exact (hlt n m hnm).symm
  intro a b hab
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hab)
  have hb : b + 1 = (a + 1) + (c + 1) := by omega
  rw [hb, pow_add g (a + 1) (c + 1), pow_add h (a + 1) (c + 1)]
  have h1 : (g ^ (a + 1) * e * h ^ (a + 1)) *
      (g ^ (a + 1) * g ^ (c + 1) * e * (h ^ (a + 1) * h ^ (c + 1))) =
      g ^ (a + 1) * (e * (g ^ (c + 1) * e * h ^ (c + 1))) * h ^ (a + 1) := by
    calc (g ^ (a + 1) * e * h ^ (a + 1)) *
            (g ^ (a + 1) * g ^ (c + 1) * e * (h ^ (a + 1) * h ^ (c + 1)))
        = g ^ (a + 1) * (e * h ^ (a + 1) * g ^ (a + 1)) * g ^ (c + 1) * e *
            h ^ (a + 1) * h ^ (c + 1) := by simp only [mul_assoc]
      _ = g ^ (a + 1) * e * g ^ (c + 1) * e * h ^ (a + 1) * h ^ (c + 1) := by
          rw [e_mul_h_pow_mul_g_pow hcomm hnc1]
      _ = g ^ (a + 1) * (e * (g ^ (c + 1) * e * h ^ (c + 1))) * h ^ (a + 1) := by
          have hpow_comm : h ^ (a + 1) * h ^ (c + 1) = h ^ (c + 1) * h ^ (a + 1) := by
            rw [← pow_add, ← pow_add, Nat.add_comm]
          rw [mul_assoc _ (h ^ (a + 1)) (h ^ (c + 1)), hpow_comm]
          simp only [mul_assoc]
  have h2 : (g ^ (a + 1) * g ^ (c + 1) * e * (h ^ (a + 1) * h ^ (c + 1))) *
      (g ^ (a + 1) * e * h ^ (a + 1)) =
      g ^ (a + 1) * ((g ^ (c + 1) * e * h ^ (c + 1)) * e) * h ^ (a + 1) := by
    have hpow_comm : h ^ (a + 1) * h ^ (c + 1) = h ^ (c + 1) * h ^ (a + 1) := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    calc (g ^ (a + 1) * g ^ (c + 1) * e * (h ^ (a + 1) * h ^ (c + 1))) *
            (g ^ (a + 1) * e * h ^ (a + 1))
        = (g ^ (a + 1) * g ^ (c + 1) * e * (h ^ (c + 1) * h ^ (a + 1))) *
            (g ^ (a + 1) * e * h ^ (a + 1)) := by rw [hpow_comm]
      _ = g ^ (a + 1) * g ^ (c + 1) * e * h ^ (c + 1) *
            (h ^ (a + 1) * g ^ (a + 1) * e) * h ^ (a + 1) := by simp only [mul_assoc]
      _ = g ^ (a + 1) * ((g ^ (c + 1) * e * h ^ (c + 1)) * e) * h ^ (a + 1) := by
          rw [h_pow_mul_g_pow_mul_e hcomm hnc1]
          simp only [mul_assoc]
  rw [h1, h2, (hnc2 c).1]

private lemma conjNeg_comm_conjNeg (hcomm : h * g = g * h)
    (hnc1 : h * g * e = e ∧ e * g * h = e)
    (hnc2 : ∀ n : ℕ,
      e * (g ^ (n + 1) * e * h ^ (n + 1)) = (g ^ (n + 1) * e * h ^ (n + 1)) * e ∧
      e * (h ^ (n + 1) * e * g ^ (n + 1)) = (h ^ (n + 1) * e * g ^ (n + 1)) * e)
    (m n : ℕ) :
    (h ^ (m + 1) * e * g ^ (m + 1)) * (h ^ (n + 1) * e * g ^ (n + 1)) =
      (h ^ (n + 1) * e * g ^ (n + 1)) * (h ^ (m + 1) * e * g ^ (m + 1)) :=
  conjPos_comm_conjPos hcomm.symm
    ⟨by rw [← hcomm]; exact hnc1.1, by rw [mul_assoc, hcomm, ← mul_assoc]; exact hnc1.2⟩
    (fun k ↦ ⟨(hnc2 k).2, (hnc2 k).1⟩) m n

private lemma conjPos_comm_conjNeg (hghg : g * h * g = g) (hhgh : h * g * h = h)
    (hcomm : h * g = g * h)
    (hnc2 : ∀ n : ℕ,
      e * (g ^ (n + 1) * e * h ^ (n + 1)) = (g ^ (n + 1) * e * h ^ (n + 1)) * e ∧
      e * (h ^ (n + 1) * e * g ^ (n + 1)) = (h ^ (n + 1) * e * g ^ (n + 1)) * e)
    (m n : ℕ) :
    (g ^ (m + 1) * e * h ^ (m + 1)) * (h ^ (n + 1) * e * g ^ (n + 1)) =
      (h ^ (n + 1) * e * g ^ (n + 1)) * (g ^ (m + 1) * e * h ^ (m + 1)) := by
  let k := m + n + 1
  have hk_eq : m + 1 + (n + 1) = k + 1 := by omega
  have hg_split : g ^ (n + 1) = g ^ (k + 1) * h ^ (m + 1) := by
    have hpow : g ^ (k + 1) = g ^ (m + 1) * g ^ (n + 1) := by rw [← hk_eq, pow_add]
    rw [hpow, mul_assoc, Commute.pow_pow hcomm.symm (n + 1) (m + 1), ← mul_assoc,
      g_pow_mul_h_pow_mul_g_pow hghg hcomm]
  calc (g ^ (m + 1) * e * h ^ (m + 1)) * (h ^ (n + 1) * e * g ^ (n + 1))
      = g ^ (m + 1) * e * (h ^ (m + 1) * h ^ (n + 1)) * e * g ^ (n + 1) := by
          simp only [mul_assoc]
    _ = g ^ (m + 1) * e * h ^ (k + 1) * e * (g ^ (k + 1) * h ^ (m + 1)) := by
        rw [← pow_add, hk_eq, hg_split]
    _ = g ^ (m + 1) * (e * (h ^ (k + 1) * e * g ^ (k + 1))) * h ^ (m + 1) := by
        simp only [mul_assoc]
    _ = g ^ (m + 1) * ((h ^ (k + 1) * e * g ^ (k + 1)) * e) * h ^ (m + 1) := by
        rw [(hnc2 k).2]
    _ = g ^ (m + 1) * (h ^ (m + 1) * h ^ (n + 1)) * e * (g ^ (m + 1) * g ^ (n + 1)) * e *
          h ^ (m + 1) := by
        rw [← hk_eq]
        simp only [pow_add, mul_assoc]
    _ = (g ^ (m + 1) * h ^ (m + 1) * h ^ (n + 1)) * e * (g ^ (m + 1) * g ^ (n + 1)) * e *
          h ^ (m + 1) := by
        simp only [mul_assoc]
    _ = h ^ (n + 1) * e * g ^ (n + 1) * (g ^ (m + 1) * e * h ^ (m + 1)) := by
        rw [g_pow_mul_h_pow_mul_h_pow hhgh hcomm]
        have hcomm_g : g ^ (m + 1) * g ^ (n + 1) = g ^ (n + 1) * g ^ (m + 1) := by
          rw [← pow_add, ← pow_add, Nat.add_comm]
        rw [hcomm_g]
        simp only [mul_assoc]

end NCAlgebra

/-! ### 2. Explicit Form and Generating Set of $r(e\langle(1, g)\rangle)$
(`\ref{lem:gen set annihilator}`) -/

/-- Generating set of $r(e\langle(1, g)\rangle)$ in Lemma `\ref{lem:gen set annihilator}`:
`{(1, e)} ∪ {(g^n e, h^n e g^n) | n ≥ 1} ∪ {(h^n e, g^n e h^n) | n ≥ 1}`. -/
def annGenSet {S : Type*} [Monoid S] (g h e : S) : Set (S × S) :=
  {(1, e)} ∪
  {p | ∃ n : ℕ, p = (g ^ (n + 1) * e, h ^ (n + 1) * e * g ^ (n + 1))} ∪
  {p | ∃ n : ℕ, p = (h ^ (n + 1) * e, g ^ (n + 1) * e * h ^ (n + 1))}

/-- Lemma `\ref{lem:gen set annihilator}`: for `ρ = ⟨(1, g)⟩`, the right annihilator congruence
`r(eρ)` equals `{(u, v) | ∃ n, g^n e u = e v ∨ h^n e u = e v}` and is generated by
`annGenSet g h e`. -/
theorem rightAnnCong_rightConGen_one_g {S : Type*} [Monoid S] {g h e : S}
    (hghg : g * h * g = g) (hcomm : h * g = g * h)
    (hidem : IsIdempotentElem e) (hnc1 : h * g * e = e ∧ e * g * h = e)
    (hnc2 : ∀ n : ℕ,
      e * (g ^ (n + 1) * e * h ^ (n + 1)) = (g ^ (n + 1) * e * h ^ (n + 1)) * e ∧
      e * (h ^ (n + 1) * e * g ^ (n + 1)) = (h ^ (n + 1) * e * g ^ (n + 1)) * e) :
    (∀ u v : S,
      (rightAnnCong e (rightConGen ({(1, g)} : Set (S × S)))).rel u v ↔
        ∃ n : ℕ, g ^ n * e * u = e * v ∨ h ^ n * e * u = e * v) ∧
    rightAnnCong e (rightConGen ({(1, g)} : Set (S × S))) = rightConGen (annGenSet g h e) := by
  have hchar : ∀ u v : S,
      (rightAnnCong e (rightConGen ({(1, g)} : Set (S × S)))).rel u v ↔
        ∃ n : ℕ, g ^ n * e * u = e * v ∨ h ^ n * e * u = e * v := by
    intro u v
    rw [rightAnnCong_rel_iff, rightConGen_singleton_one_eq]
    constructor
    · rintro ⟨m, n, hmn⟩
      by_cases hle : m ≤ n
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        cases k with
        | zero =>
          refine ⟨0, Or.inr ?_⟩
          have hmul := congrArg (h ^ m * ·) hmn
          simp only [Nat.add_zero, ← mul_assoc] at hmul
          rw [h_pow_mul_g_pow_mul_e hcomm hnc1 m] at hmul
          simpa only [pow_zero, one_mul] using hmul
        | succ k =>
          refine ⟨k + 1, Or.inr ?_⟩
          have hmul := congrArg (h ^ m * ·) hmn
          simp only [← mul_assoc] at hmul
          rw [h_pow_mul_g_pow_mul_e hcomm hnc1 m, pow_add, ← mul_assoc (h ^ m),
            h_pow_mul_g_pow_mul_g_pow hghg hcomm m k] at hmul
          calc h ^ (k + 1) * e * u = h ^ (k + 1) * (e * u) := by simp only [mul_assoc]
            _ = h ^ (k + 1) * (g ^ (k + 1) * e * v) := by rw [hmul]
            _ = (h ^ (k + 1) * g ^ (k + 1) * e) * v := by simp only [mul_assoc]
            _ = e * v := by rw [h_pow_mul_g_pow_mul_e hcomm hnc1 (k + 1)]
      · have hle' : n ≤ m := Nat.le_of_not_ge hle
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle'
        cases k with
        | zero =>
          refine ⟨0, Or.inl ?_⟩
          have hmul := congrArg (h ^ n * ·) hmn
          simp only [Nat.add_zero, ← mul_assoc] at hmul
          rw [h_pow_mul_g_pow_mul_e hcomm hnc1 n] at hmul
          simpa only [pow_zero, one_mul] using hmul
        | succ k =>
          refine ⟨k + 1, Or.inl ?_⟩
          have hmul := congrArg (h ^ n * ·) hmn
          simp only [← mul_assoc] at hmul
          rw [h_pow_mul_g_pow_mul_e hcomm hnc1 n, pow_add, ← mul_assoc (h ^ n),
            h_pow_mul_g_pow_mul_g_pow hghg hcomm n k] at hmul
          exact hmul
    · rintro ⟨n, hgn | hhn⟩
      · refine ⟨n, 0, ?_⟩
        simpa only [pow_zero, one_mul, mul_assoc] using hgn
      · refine ⟨0, n, ?_⟩
        have hmul := congrArg (g ^ n * ·) hhn
        simp only [pow_zero, one_mul, ← mul_assoc] at hmul ⊢
        rw [g_pow_mul_h_pow_mul_e hcomm hnc1 n] at hmul
        exact hmul
  refine ⟨hchar, RightCon.ext_rel_iff.mpr fun u v ↦ ⟨?_, ?_⟩⟩
  · intro huv
    let σ := rightConGen (annGenSet g h e)
    have h1e : σ.rel 1 e :=
      rightConGen_of_mem (Or.inl (Or.inl (Set.mem_singleton (1, e))))
    have h_self_e : ∀ x : S, σ.rel x (e * x) := fun x ↦ by
      simpa only [one_mul] using σ.mul_right h1e x
    rcases (hchar u v).mp huv with ⟨n, hgn | hhn⟩
    · cases n with
      | zero =>
        simp only [pow_zero, one_mul] at hgn
        exact σ.trans (h_self_e u) (hgn ▸ σ.symm (h_self_e v))
      | succ k =>
        have hgen : σ.rel (g ^ (k + 1) * e) (h ^ (k + 1) * e * g ^ (k + 1)) :=
          rightConGen_of_mem (Or.inl (Or.inr ⟨k, rfl⟩))
        have hstep1 : σ.rel (g ^ (k + 1) * e * (e * u))
            ((h ^ (k + 1) * e * g ^ (k + 1)) * (e * u)) :=
          σ.mul_right hgen (e * u)
        have hstep1_lhs : g ^ (k + 1) * e * (e * u) = e * v := by
          rw [← mul_assoc (g ^ (k + 1) * e), mul_assoc (g ^ (k + 1)) e e, hidem.eq, hgn]
        have hstep1_rhs : (h ^ (k + 1) * e * g ^ (k + 1)) * (e * u) = e * u := by
          calc (h ^ (k + 1) * e * g ^ (k + 1)) * (e * u)
              = (h ^ (k + 1) * e * g ^ (k + 1)) * ((e * e) * u) :=
                  congrArg (fun x ↦ (h ^ (k + 1) * e * g ^ (k + 1)) * (x * u)) hidem.eq.symm
            _ = ((h ^ (k + 1) * e * g ^ (k + 1)) * e) * (e * u) := by simp only [mul_assoc]
            _ = (e * (h ^ (k + 1) * e * g ^ (k + 1))) * (e * u) := by rw [(hnc2 k).2]
            _ = e * h ^ (k + 1) * (e * (g ^ (k + 1) * e * u)) := by simp only [mul_assoc]
            _ = e * h ^ (k + 1) * (e * (e * v)) := by rw [hgn]
            _ = e * h ^ (k + 1) * ((e * e) * v) := by simp only [mul_assoc]
            _ = e * h ^ (k + 1) * (e * v) := by rw [hidem.eq]
            _ = e * h ^ (k + 1) * (g ^ (k + 1) * e * u) := by rw [← hgn]
            _ = (e * h ^ (k + 1) * g ^ (k + 1)) * (e * u) := by simp only [mul_assoc]
            _ = e * (e * u) := by rw [e_mul_h_pow_mul_g_pow hcomm hnc1]
            _ = e * u := by rw [← mul_assoc, hidem.eq]
        rw [hstep1_lhs, hstep1_rhs] at hstep1
        exact σ.trans (h_self_e u) (σ.trans (σ.symm hstep1) (σ.symm (h_self_e v)))
    · cases n with
      | zero =>
        simp only [pow_zero, one_mul] at hhn
        exact σ.trans (h_self_e u) (hhn ▸ σ.symm (h_self_e v))
      | succ k =>
        have hgen : σ.rel (h ^ (k + 1) * e) (g ^ (k + 1) * e * h ^ (k + 1)) :=
          rightConGen_of_mem (Or.inr ⟨k, rfl⟩)
        have hstep1 : σ.rel (h ^ (k + 1) * e * (e * u))
            ((g ^ (k + 1) * e * h ^ (k + 1)) * (e * u)) :=
          σ.mul_right hgen (e * u)
        have hstep1_lhs : h ^ (k + 1) * e * (e * u) = e * v := by
          rw [← mul_assoc (h ^ (k + 1) * e), mul_assoc (h ^ (k + 1)) e e, hidem.eq, hhn]
        have hstep1_rhs : (g ^ (k + 1) * e * h ^ (k + 1)) * (e * u) = e * u := by
          calc (g ^ (k + 1) * e * h ^ (k + 1)) * (e * u)
              = (g ^ (k + 1) * e * h ^ (k + 1)) * ((e * e) * u) :=
                  congrArg (fun x ↦ (g ^ (k + 1) * e * h ^ (k + 1)) * (x * u)) hidem.eq.symm
            _ = ((g ^ (k + 1) * e * h ^ (k + 1)) * e) * (e * u) := by simp only [mul_assoc]
            _ = (e * (g ^ (k + 1) * e * h ^ (k + 1))) * (e * u) := by rw [(hnc2 k).1]
            _ = e * g ^ (k + 1) * (e * (h ^ (k + 1) * e * u)) := by simp only [mul_assoc]
            _ = e * g ^ (k + 1) * (e * (e * v)) := by rw [hhn]
            _ = e * g ^ (k + 1) * ((e * e) * v) := by simp only [mul_assoc]
            _ = e * g ^ (k + 1) * (e * v) := by rw [hidem.eq]
            _ = e * g ^ (k + 1) * (h ^ (k + 1) * e * u) := by rw [← hhn]
            _ = (e * g ^ (k + 1) * h ^ (k + 1)) * (e * u) := by
                simp only [mul_assoc]
            _ = e * (e * u) := by rw [e_mul_g_pow_mul_h_pow hcomm hnc1]
            _ = e * u := by rw [← mul_assoc, hidem.eq]
        rw [hstep1_lhs, hstep1_rhs] at hstep1
        exact σ.trans (h_self_e u) (σ.trans (σ.symm hstep1) (σ.symm (h_self_e v)))
  · intro huv
    have hle : rightConGen (annGenSet g h e) ≤
        rightAnnCong e (rightConGen ({(1, g)} : Set (S × S))) := by
      refine rightConGen_le_iff.mpr fun p hp ↦ (hchar p.1 p.2).mpr ?_
      rcases hp with (h1 | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · rw [Set.mem_singleton_iff.mp h1]
        exact ⟨0, Or.inl (by simp [hidem.eq])⟩
      · refine ⟨k + 1, Or.inr ?_⟩
        calc h ^ (k + 1) * e * (g ^ (k + 1) * e)
            = (h ^ (k + 1) * e * g ^ (k + 1)) * e := by simp only [mul_assoc]
          _ = e * (h ^ (k + 1) * e * g ^ (k + 1)) := (hnc2 k).2.symm
      · refine ⟨k + 1, Or.inl ?_⟩
        calc g ^ (k + 1) * e * (h ^ (k + 1) * e)
            = (g ^ (k + 1) * e * h ^ (k + 1)) * e := by simp only [mul_assoc]
          _ = e * (g ^ (k + 1) * e * h ^ (k + 1)) := (hnc2 k).1.symm
    exact hle huv

/-! ### 3. Strict Ascending Chain and Non-Coherency
(`\ref{thm:tauN neq tauN+}`, `\ref{thm:helptheorem}`, `\ref{cor:Pforbid}`) -/

/-- The `n`-th finite-level generator subset $Y_n$ of `annGenSet g h e`
(`\ref{thm:tauN neq tauN+}`). -/
def ySet {S : Type*} [Monoid S] (g h e : S) (n : ℕ) : Set (S × S) :=
  {(1, e)} ∪
  {p | ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ p = (g ^ k * e, h ^ k * e * g ^ k)} ∪
  {p | ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ p = (h ^ k * e, g ^ k * e * h ^ k)}

private lemma ySet_subset_succ {S : Type*} [Monoid S] (g h e : S) (n : ℕ) :
    ySet g h e n ⊆ ySet g h e (n + 1) := by
  rintro p ((h1 | ⟨k, hk0, hkn, rfl⟩) | ⟨k, hk0, hkn, rfl⟩)
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr ⟨k, hk0, Nat.le_succ_of_le hkn, rfl⟩)
  · exact Or.inr ⟨k, hk0, Nat.le_succ_of_le hkn, rfl⟩

private lemma ySet_subset_annGenSet {S : Type*} [Monoid S] (g h e : S) (n : ℕ) :
    ySet g h e n ⊆ annGenSet g h e := by
  rintro p ((h1 | ⟨k, hk0, _, rfl⟩) | ⟨k, hk0, _, rfl⟩)
  · exact Or.inl (Or.inl h1)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    exact Or.inl (Or.inr ⟨j, rfl⟩)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    exact Or.inr ⟨j, rfl⟩

private lemma annGenSet_subset_iUnion_ySet {S : Type*} [Monoid S] (g h e : S) :
    annGenSet g h e ⊆ ⋃ n : ℕ, ySet g h e (n + 1) := by
  rintro p ((h1 | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl h1)⟩
  · exact Set.mem_iUnion.mpr ⟨k, Or.inl (Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl, rfl⟩)⟩
  · exact Set.mem_iUnion.mpr ⟨k, Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl, rfl⟩⟩

private lemma ySet_step_only_one_e {S : Type*} [Monoid S] {g h e : S}
    (hnc : SatisfiesNCConditions g h e) (N : ℕ) {c d t : S}
    (hcd : (c, d) ∈ ySet g h e N ∨ (d, c) ∈ ySet g h e N)
    (heq : e * (c * t) = e * g ^ (N + 1) * e) :
    (c, d) = (1, e) ∨ (c, d) = (e, 1) := by
  rcases hnc with ⟨hghg, hhgh, hcomm, hidem, hnc1, hnc2, _, hnc4⟩
  have h_not_pos : ∀ j : ℕ, j < N →
      (g ^ (j + 1) * e * h ^ (j + 1)) * c = c → False := by
    intro j hjN hfc
    let f := g ^ (j + 1) * e * h ^ (j + 1)
    let x := e * g ^ (N + 1) * e * h ^ (N + 1)
    have hfx : f * x = x := by
      calc f * x = (f * (e * g ^ (N + 1) * e)) * h ^ (N + 1) := by simp only [f, x, mul_assoc]
        _ = (f * (e * (c * t))) * h ^ (N + 1) := by rw [heq]
        _ = ((f * e) * (c * t)) * h ^ (N + 1) := by simp only [mul_assoc]
        _ = ((e * f) * (c * t)) * h ^ (N + 1) := by rw [← (hnc2 j).1]
        _ = (e * ((f * c) * t)) * h ^ (N + 1) := by simp only [mul_assoc]
        _ = (e * (c * t)) * h ^ (N + 1) := by rw [hfc]
        _ = x := by rw [heq]
    have hcomm_fx : f * x = x * f := by
      calc f * x = (f * e) * (g ^ (N + 1) * e * h ^ (N + 1)) := by simp only [f, x, mul_assoc]
        _ = (e * f) * (g ^ (N + 1) * e * h ^ (N + 1)) := by rw [← (hnc2 j).1]
        _ = e * (f * (g ^ (N + 1) * e * h ^ (N + 1))) := by simp only [mul_assoc]
        _ = e * ((g ^ (N + 1) * e * h ^ (N + 1)) * f) := by
              rw [conjPos_comm_conjPos hcomm hnc1 hnc2 j N]
        _ = x * f := by simp only [x, mul_assoc]
    exact (hnc4 N).1 j hjN ⟨hfx, hcomm_fx ▸ hfx⟩
  have h_not_neg : ∀ j : ℕ, j ≤ N →
      (h ^ (j + 1) * e * g ^ (j + 1)) * c = c → False := by
    intro j hjN hfc
    let f := h ^ (j + 1) * e * g ^ (j + 1)
    let x := e * g ^ (N + 1) * e * h ^ (N + 1)
    have hfx : f * x = x := by
      calc f * x = (f * (e * g ^ (N + 1) * e)) * h ^ (N + 1) := by simp only [f, x, mul_assoc]
        _ = (f * (e * (c * t))) * h ^ (N + 1) := by rw [heq]
        _ = ((f * e) * (c * t)) * h ^ (N + 1) := by simp only [mul_assoc]
        _ = ((e * f) * (c * t)) * h ^ (N + 1) := by rw [← (hnc2 j).2]
        _ = (e * ((f * c) * t)) * h ^ (N + 1) := by simp only [mul_assoc]
        _ = (e * (c * t)) * h ^ (N + 1) := by rw [hfc]
        _ = x := by rw [heq]
    have hcomm_fx : f * x = x * f := by
      calc f * x = (f * e) * (g ^ (N + 1) * e * h ^ (N + 1)) := by simp only [f, x, mul_assoc]
        _ = (e * f) * (g ^ (N + 1) * e * h ^ (N + 1)) := by rw [← (hnc2 j).2]
        _ = e * (f * (g ^ (N + 1) * e * h ^ (N + 1))) := by simp only [mul_assoc]
        _ = e * ((g ^ (N + 1) * e * h ^ (N + 1)) * f) := by
              rw [← conjPos_comm_conjNeg hghg hhgh hcomm hnc2 N j]
        _ = x * f := by simp only [x, mul_assoc]
    exact (hnc4 N).2 j hjN ⟨hfx, hcomm_fx ▸ hfx⟩
  have h_pos_mul_left : ∀ j : ℕ,
      (g ^ (j + 1) * e * h ^ (j + 1)) * (g ^ (j + 1) * e) = g ^ (j + 1) * e := fun j ↦ by
    calc (g ^ (j + 1) * e * h ^ (j + 1)) * (g ^ (j + 1) * e)
        = g ^ (j + 1) * (e * h ^ (j + 1) * g ^ (j + 1)) * e := by simp only [mul_assoc]
      _ = g ^ (j + 1) * e * e := by rw [e_mul_h_pow_mul_g_pow hcomm hnc1]
      _ = g ^ (j + 1) * e := by rw [mul_assoc, hidem.eq]
  have h_neg_mul_left : ∀ j : ℕ,
      (h ^ (j + 1) * e * g ^ (j + 1)) * (h ^ (j + 1) * e) = h ^ (j + 1) * e := fun j ↦ by
    calc (h ^ (j + 1) * e * g ^ (j + 1)) * (h ^ (j + 1) * e)
        = h ^ (j + 1) * (e * g ^ (j + 1) * h ^ (j + 1)) * e := by simp only [mul_assoc]
      _ = h ^ (j + 1) * e * e := by rw [e_mul_g_pow_mul_h_pow hcomm hnc1]
      _ = h ^ (j + 1) * e := by rw [mul_assoc, hidem.eq]
  rcases hcd with ((h1 | ⟨k, hk0, hkN, hpair⟩) | ⟨k, hk0, hkN, hpair⟩) |
      ((h1 | ⟨k, hk0, hkN, hpair⟩) | ⟨k, hk0, hkN, hpair⟩)
  · rw [Set.mem_singleton_iff] at h1
    exact Or.inl h1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact False.elim (h_not_pos j (Nat.lt_of_succ_le hkN) (h_pos_mul_left j))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact False.elim (h_not_neg j (Nat.le_of_lt (Nat.lt_of_succ_le hkN)) (h_neg_mul_left j))
  · rw [Set.mem_singleton_iff] at h1
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact Or.inr rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact False.elim (h_not_neg j (Nat.le_of_lt (Nat.lt_of_succ_le hkN))
      (conjNeg_isIdempotent hcomm hnc1 hidem j).eq)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact False.elim (h_not_pos j (Nat.lt_of_succ_le hkN)
      (conjPos_isIdempotent hcomm hnc1 hidem j).eq)

/-- Proposition `\ref{thm:tauN neq tauN+}`: under `(NC1)`–`(NC4)`, the right congruences
`rightConGen (ySet g h e (n + 1))` and `rightConGen (ySet g h e (n + 2))` are distinct for every
`n : ℕ`. -/
theorem ySet_rightConGen_ne_succ {S : Type*} [Monoid S] {g h e : S}
    (hnc : SatisfiesNCConditions g h e) (n : ℕ) :
    rightConGen (ySet g h e (n + 1)) ≠ rightConGen (ySet g h e (n + 2)) := by
  let N := n + 1
  have hnc_copy := hnc
  rcases hnc_copy with ⟨hghg, hhgh, hcomm, hidem, hnc1, hnc2, ⟨hnc3a, _⟩, hnc4⟩
  have hmem_succ : (rightConGen (ySet g h e (N + 1))).rel
      (g ^ (N + 1) * e) (h ^ (N + 1) * e * g ^ (N + 1)) :=
    rightConGen_of_mem (Or.inl (Or.inr ⟨N + 1, Nat.succ_pos N, le_rfl, rfl⟩))
  intro heq_con
  have hmem : (rightConGen (ySet g h e N)).rel
      (g ^ (N + 1) * e) (h ^ (N + 1) * e * g ^ (N + 1)) := by
    rw [heq_con]
    exact hmem_succ
  obtain ⟨steps, hsteps⟩ := ySeq_iff_exists_isYSeqList.mp (mem_rightConGen_iff_ySeq.mp hmem)
  have h_end_impossible : ∀ (seq : List (S × S × S)) (d₀ t₀ : S), (d₀ = 1 ∨ d₀ = e) →
      e * t₀ = e * g ^ (N + 1) * e →
      IsYSeqList (ySet g h e N) (d₀ * t₀) (h ^ (N + 1) * e * g ^ (N + 1)) seq → False := by
    intro seq
    induction seq with
    | nil =>
      intro d₀ t₀ hd₀ het₀ hnil
      change d₀ * t₀ = h ^ (N + 1) * e * g ^ (N + 1) at hnil
      have he_d₀ : e * (d₀ * t₀) = e * g ^ (N + 1) * e := by
        rcases hd₀ with rfl | rfl
        · rw [one_mul, het₀]
        · rw [← mul_assoc, hidem.eq, het₀]
      rw [hnil] at he_d₀
      let x := e * g ^ (N + 1) * e * h ^ (N + 1)
      let f := h ^ (N + 1) * e * g ^ (N + 1)
      have hfx : f * x = x := by
        calc f * x = (f * (e * g ^ (N + 1) * e)) * h ^ (N + 1) := by simp only [f, x, mul_assoc]
          _ = (f * (e * f)) * h ^ (N + 1) := by rw [he_d₀]
          _ = ((f * e) * f) * h ^ (N + 1) := by simp only [mul_assoc]
          _ = ((e * f) * f) * h ^ (N + 1) := by rw [← (hnc2 N).2]
          _ = (e * (f * f)) * h ^ (N + 1) := by simp only [mul_assoc]
          _ = (e * f) * h ^ (N + 1) := by rw [(conjNeg_isIdempotent hcomm hnc1 hidem N).eq]
          _ = x := by dsimp only [x]; rw [← he_d₀]
      have hcomm_fx : f * x = x * f := by
        calc f * x = (f * e) * (g ^ (N + 1) * e * h ^ (N + 1)) := by simp only [f, x, mul_assoc]
          _ = (e * f) * (g ^ (N + 1) * e * h ^ (N + 1)) := by rw [← (hnc2 N).2]
          _ = e * (f * (g ^ (N + 1) * e * h ^ (N + 1))) := by simp only [mul_assoc]
          _ = e * ((g ^ (N + 1) * e * h ^ (N + 1)) * f) := by
                rw [← conjPos_comm_conjNeg hghg hhgh hcomm hnc2 N N]
          _ = x * f := by simp only [x, mul_assoc]
      exact (hnc4 N).2 N le_rfl ⟨hfx, hcomm_fx ▸ hfx⟩
    | cons s rest ih =>
      rcases s with ⟨c, d, t⟩
      intro d₀ t₀ hd₀ het₀ ⟨hcd, hstart, hrest⟩
      have he_ct : e * (c * t) = e * g ^ (N + 1) * e := by
        rw [← hstart]
        rcases hd₀ with rfl | rfl
        · rw [one_mul, het₀]
        · rw [← mul_assoc, hidem.eq, het₀]
      have hcd_one_e := ySet_step_only_one_e hnc N hcd he_ct
      have hd : d = 1 ∨ d = e := by
        rcases hcd_one_e with h1 | h2
        · exact Or.inr (Prod.mk.inj h1).2
        · exact Or.inl (Prod.mk.inj h2).2
      have het : e * t = e * g ^ (N + 1) * e := by
        rcases hcd_one_e with h1 | h2
        · have hc1 : c = 1 := (Prod.mk.inj h1).1
          rw [hc1, one_mul] at he_ct
          exact he_ct
        · have hce : c = e := (Prod.mk.inj h2).1
          rw [hce, ← mul_assoc, hidem.eq] at he_ct
          exact he_ct
      exact ih d t hd het hrest
  cases steps with
  | nil =>
    change g ^ (N + 1) * e = h ^ (N + 1) * e * g ^ (N + 1) at hsteps
    let a := g ^ (N + 1) * e * h ^ (N + 1)
    let f := h ^ (N + 1) * e * g ^ (N + 1)
    have hfa : f * a = a := by
      calc f * a = (f * (g ^ (N + 1) * e)) * h ^ (N + 1) := by simp only [f, a, mul_assoc]
        _ = (f * f) * h ^ (N + 1) := by rw [hsteps]
        _ = f * h ^ (N + 1) := by rw [(conjNeg_isIdempotent hcomm hnc1 hidem N).eq]
        _ = a := by dsimp only [a, f]; rw [← hsteps]
    have hcomm_fa : f * a = a * f :=
      (conjPos_comm_conjNeg hghg hhgh hcomm hnc2 N N).symm
    exact (hnc3a N N).1 ⟨hfa, hcomm_fa ▸ hfa⟩
  | cons s rest =>
    rcases s with ⟨c, d, t⟩
    rcases hsteps with ⟨hcd, hstart, hrest⟩
    have he_ct : e * (c * t) = e * g ^ (N + 1) * e := by
      rw [← hstart, ← mul_assoc]
    have hcd_one_e := ySet_step_only_one_e hnc N hcd he_ct
    have hd : d = 1 ∨ d = e := by
      rcases hcd_one_e with h1 | h2
      · exact Or.inr (Prod.mk.inj h1).2
      · exact Or.inl (Prod.mk.inj h2).2
    have het : e * t = e * g ^ (N + 1) * e := by
      rcases hcd_one_e with h1 | h2
      · have hc1 : c = 1 := (Prod.mk.inj h1).1
        rw [hc1, one_mul] at he_ct
        exact he_ct
      · have hce : c = e := (Prod.mk.inj h2).1
        rw [hce, ← mul_assoc, hidem.eq] at he_ct
        exact he_ct
    exact h_end_impossible rest d t hd het hrest

private lemma satisfiesNCConditions_op {S : Type*} [Monoid S] {g h e : S}
    (hnc : SatisfiesNCConditions g h e) :
    SatisfiesNCConditions (MulOpposite.op h) (MulOpposite.op g) (MulOpposite.op e) := by
  rcases hnc with ⟨hghg, hhgh, hcomm, hidem, hnc1, hnc2, ⟨hnc3a, hnc3b⟩, hnc4⟩
  have op_idemLE : ∀ x y : S,
      IdemLE (MulOpposite.op x) (MulOpposite.op y) ↔ IdemLE x y := by
    intro x y
    simp only [idemLE_iff, ← MulOpposite.op_mul, MulOpposite.op_inj, and_comm]
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩,
    ⟨fun m n ↦ ⟨?_, ?_⟩, fun m n hmn ↦ ⟨?_, ?_⟩⟩, fun n ↦ ⟨fun k hkn ↦ ?_, fun k hkn ↦ ?_⟩⟩
  · simp only [← MulOpposite.op_mul, MulOpposite.op_inj]
    simpa only [mul_assoc] using hhgh
  · simp only [← MulOpposite.op_mul, MulOpposite.op_inj]
    simpa only [mul_assoc] using hghg
  · simp only [← MulOpposite.op_mul, hcomm.symm]
  · simp only [IsIdempotentElem, ← MulOpposite.op_mul, hidem.eq]
  · simp only [← MulOpposite.op_mul, MulOpposite.op_inj]
    calc e * (h * g) = e * g * h := by rw [hcomm, mul_assoc]
      _ = e := hnc1.2
  · simp only [← MulOpposite.op_mul, MulOpposite.op_inj]
    calc g * (h * e) = h * g * e := by rw [← mul_assoc, hcomm]
      _ = e := hnc1.1
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.op_inj]
    simpa only [mul_assoc] using (hnc2 n).1.symm
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.op_inj]
    simpa only [mul_assoc] using (hnc2 n).2.symm
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    simpa only [mul_assoc] using (hnc3a m n).1
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    simpa only [mul_assoc] using (hnc3a m n).2
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    simpa only [mul_assoc] using (hnc3b m n hmn).1
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    simpa only [mul_assoc] using (hnc3b m n hmn).2
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    have heq : g ^ (n + 1) * (e * (h ^ (n + 1) * e)) = e * g ^ (n + 1) * e * h ^ (n + 1) := by
      simpa only [mul_assoc] using (hnc2 n).1.symm
    rw [heq]
    simpa only [mul_assoc] using (hnc4 n).1 k hkn
  · simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul, op_idemLE]
    have heq : g ^ (n + 1) * (e * (h ^ (n + 1) * e)) = e * g ^ (n + 1) * e * h ^ (n + 1) := by
      simpa only [mul_assoc] using (hnc2 n).1.symm
    rw [heq]
    simpa only [mul_assoc] using (hnc4 n).2 k hkn

private theorem not_isRightCoherent_of_nc {S : Type*} [Monoid S] {g h e : S}
    (hnc : SatisfiesNCConditions g h e) : ¬ IsRightCoherent S := by
  have hnc_copy := hnc
  rcases hnc_copy with ⟨hghg, _, hcomm, hidem, hnc1, hnc2, _, _⟩
  let σ : ℕ → RightCon S := fun n ↦ rightConGen (ySet g h e (n + 1))
  have hstrict : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_ne (rightConGen_mono (ySet_subset_succ g h e (n + 1)))
      (ySet_rightConGen_ne_succ hnc n)
  have hnot_fg : ¬ (⨆ n, σ n).IsFG := not_isFG_iSup_of_strictMono hstrict
  have hsup_eq : ⨆ n, σ n = rightAnnCong e (rightConGen ({(1, g)} : Set (S × S))) := by
    rw [(rightAnnCong_rightConGen_one_g hghg hcomm hidem hnc1 hnc2).2]
    apply le_antisymm
    · exact iSup_le fun n ↦ rightConGen_mono (ySet_subset_annGenSet g h e (n + 1))
    · refine rightConGen_le_iff.mpr fun p hp ↦ ?_
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (annGenSet_subset_iUnion_ySet g h e hp)
      exact le_iSup σ n (rightConGen_of_mem hn)
  intro hrc
  have hρ_fg : (rightConGen ({(1, g)} : Set (S × S))).IsFG :=
    rightCon_isFG_iff.mpr ⟨{(1, g)}, by simp⟩
  have hgould := ((Monoid.isRightCoherent_tfae S).out 1 3).mp hrc
  obtain ⟨_, hann_fg⟩ := hgould hρ_fg e e
  have hann_fg' : (rightAnnCong e (rightConGen ({(1, g)} : Set (S × S)))).IsFG :=
    (congrArg SMulCon.FG
      (Semigroup.rightAnnCong_eq_rightAnnihilatorCon e
        (rightConGen ({(1, g)} : Set (S × S))))).mpr hann_fg
  rw [← hsup_eq] at hann_fg'
  exact hnot_fg hann_fg'

/-- Theorem `\ref{thm:helptheorem}`: if a monoid `S` contains elements `g, h, e` satisfying
`(NC1)`–`(NC4)`, then `S` is neither right coherent nor left coherent. -/
theorem not_isRightCoherent_and_not_isLeftCoherent_of_nc {S : Type*} [Monoid S] {g h e : S}
    (hnc : SatisfiesNCConditions g h e) :
    ¬ IsRightCoherent S ∧ ¬ IsLeftCoherent S := by
  refine ⟨not_isRightCoherent_of_nc hnc, fun hL ↦ ?_⟩
  let eOp : Sᵐᵒᵖᵐᵒᵖ ≃* S :=
    { toFun := fun x ↦ x.unop.unop
      invFun := fun x ↦ MulOpposite.op (MulOpposite.op x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hR : IsRightCoherent Sᵐᵒᵖ := (_root_.MulEquiv.isLeftCoherent_iff eOp).mpr hL
  exact not_isRightCoherent_of_nc (satisfiesNCConditions_op hnc) hR

/-- Corollary `\ref{cor:Pforbid}`: any monoid admitting an injective monoid homomorphism from
`PresentedP` is neither right coherent nor left coherent. -/
theorem not_isRightCoherent_and_not_isLeftCoherent_of_emb_presentedP {S : Type*} [Monoid S]
    (φ : PresentedP →* S) (hinj : Function.Injective φ) :
    ¬ IsRightCoherent S ∧ ¬ IsLeftCoherent S :=
  not_isRightCoherent_and_not_isLeftCoherent_of_nc
    (presentedP_satisfiesNCConditions.mapHom φ hinj)

end Papers.arxiv_2312_13665
