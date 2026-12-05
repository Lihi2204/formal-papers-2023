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

public import Papers.arxiv_2308_04676.MOCSDiff

/-!
# Direct Construction of Flexible-Length MOCSs (`arXiv:2308.04676v1`, Section 3)

This module proves the flexible-length Mutually Orthogonal Complementary Set (MOCS) construction,
its binary specialization, and its explicit ternary $(3, 27, 108)$-MOCS instance from Section 3 of
Hongyang Xiao and Xiwang Cao, *"New Constructions of Mutually Orthogonal Complementary Sets and
Z-Complementary Code Sets Based on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.theorem_3_6_mocs`: `mocsCodeSet` forms a $(q^{d'}, q^{v+d}, L)$-MOCS
  of flexible length $L = a_m q^{m-1} + \sum_{k=1}^{v-1} a_k q^{m - v + k - 1} + q^u$.
* `Papers.arxiv_2308_04676.remark_3_7_binary_length`,
  `Papers.arxiv_2308_04676.remark_3_7_binary_mocs`: specialization to binary non-power-of-two
  lengths $L = 2^{m-1} + 2^u$.
* `Papers.arxiv_2308_04676.example38Equiv`, `Papers.arxiv_2308_04676.example38MOCS`,
  `Papers.arxiv_2308_04676.example_3_8_mocs`: explicit ternary $(3, 27, 108)$-MOCS.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 3):
  - Theorem 3.6 (`\label{thm1}`, lines 218–305): `theorem_3_6_mocs`.
  - Remark 3.7 (lines 306–308): `remark_3_7_binary_length`, `remark_3_7_binary_mocs`.
  - Example 3.8 (lines 310–312): `example38Equiv`, `example38MOCS`, `example_3_8_mocs`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section3MOCS

private lemma dite_true {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = a h := by
  split_ifs
  rfl

private lemma sum_phaseChar_shift_eq_zero {q K : ℕ} [NeZero q] (hq : 2 ≤ q)
    (s : Fin K) {diff : ZMod q} (hdiff : diff ≠ 0) (f : Fin (q ^ K) → ZMod q)
    (hstep : ∀ (n : Fin (q ^ K)) (t : ZMod q),
      f ⟨qShiftDigit q K n.val s t,
          qShiftDigit_lt (by omega) s t⟩ = f n + diff * t) :
    ∑ n : Fin (q ^ K), phaseChar q (f n) = 0 := by
  set S_n := ∑ n : Fin (q ^ K), phaseChar q (f n)
  have hmul : ∀ t : ZMod q, phaseChar q (diff * t) * S_n = S_n := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun n _ ↦ ⟨qShiftDigit q K n.val s t,
        qShiftDigit_lt (by omega) s t⟩)
      (fun n _ ↦ ⟨qShiftDigit q K n.val s (-t),
        qShiftDigit_lt (by omega) s (-t)⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun n _ ↦ Fin.ext (by
        dsimp
        rw [qShiftDigit_add (by omega), add_neg_cancel,
          qShiftDigit_zero n.isLt]))
      (fun n _ ↦ Fin.ext (by
        dsimp
        rw [qShiftDigit_add (by omega), neg_add_cancel,
          qShiftDigit_zero n.isLt]))
      (fun n _ ↦ by
        rw [hstep n t, ← phaseChar_add, add_comm])
  have hsum_q : (∑ t : ZMod q, phaseChar q (diff * t)) * S_n =
      (q : ℂ) * S_n := by
    rw [Finset.sum_mul]
    have hconst : (∑ x : ZMod q, S_n) = (q : ℂ) * S_n := by simp [Finset.card_univ, ZMod.card]
    rw [← hconst]
    exact Finset.sum_congr rfl fun t _ ↦ hmul t
  rw [sum_phaseChar_mul_eq_zero hdiff, zero_mul] at hsum_q
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact (mul_eq_zero.mp hsum_q.symm).resolve_left hq0

private lemma mocs_case1_sum_eq_zero {q m d d' v : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p p' : Fin (q ^ d')) (i j : ℕ)
    (hcase : (∃ α : Fin d,
        qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val ≠
          qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val) ∨
      (∃ k : Fin v,
        qDigit q i (m - v + k.val) ≠
          qDigit q j (m - v + k.val))) :
    ∑ n : Fin (q ^ (v + d)),
      phaseChar q
        (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n
          (qDigits q m i) -
         mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n
          (qDigits q m j)) = 0 := by
  let xi := qDigits q m i
  let xj := qDigits q m j
  let aSum (n₀ : ℕ) (x : Fin m → ZMod q) : ZMod q :=
    ∑ α : Fin d, qDigits q (v + d) n₀ ⟨α.val, by omega⟩ *
      x (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))
  let kSum (n₀ : ℕ) (x : Fin m → ZMod q) : ZMod q :=
    ∑ k : Fin v, qDigits q (v + d) n₀ ⟨d + k.val, by omega⟩ *
      x (hiCoord (by omega) k)
  let f : Fin (q ^ (v + d)) → ZMod q := fun n ↦
    mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n xi -
    mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n xj
  rcases hcase with ⟨α₀, hne⟩ | ⟨k₀, hne⟩
  · let s : Fin (v + d) := ⟨α₀.val, by omega⟩
    let diff := qDigit q i (π ⟨α₀, ⟨0, hlen α₀⟩⟩).val -
      qDigit q j (π ⟨α₀, ⟨0, hlen α₀⟩⟩).val
    refine sum_phaseChar_shift_eq_zero hq s (sub_ne_zero.mpr hne) f fun n t ↦ ?_
    let n' := qShiftDigit q (v + d) n.val s t
    have h1 : aSum n' xi - aSum n' xj = (aSum n.val xi - aSum n.val xj) + diff * t := by
      dsimp only [aSum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hterm : ∀ α : Fin d,
          (qDigits q (v + d) n' ⟨α.val, by omega⟩ *
            xi (loCoord (π ⟨α, ⟨0, hlen α⟩⟩)) -
           qDigits q (v + d) n' ⟨α.val, by omega⟩ *
            xj (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))) =
          (qDigits q (v + d) n.val ⟨α.val, by omega⟩ *
            xi (loCoord (π ⟨α, ⟨0, hlen α⟩⟩)) -
           qDigits q (v + d) n.val ⟨α.val, by omega⟩ *
            xj (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))) +
          if α = α₀ then diff * t else 0 := by
        intro α
        simp only [qDigits_apply]
        dsimp only [n']
        by_cases hα : α = α₀
        · subst hα
          have hs_eq : (⟨α.val, by omega⟩ : Fin (v + d)).val = s.val := rfl
          rw [hs_eq, qDigit_qShiftDigit_self (by omega) s t, ite_eq_left rfl]
          dsimp only [diff, xi, xj]
          simp only [qDigits_apply, loCoord_val]
          change (qDigit q n.val s.val + t) *
              qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val -
            (qDigit q n.val s.val + t) *
              qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val = _
          have hs_eq' : s.val = α.val := rfl
          rw [hs_eq']
          ring
        · have hs_ne : (⟨α.val, by omega⟩ : Fin (v + d)) ≠ s :=
            fun h' ↦ hα (Fin.ext (Fin.mk.inj h'))
          rw [qDigit_qShiftDigit_ne (by omega) hs_ne t,
            ite_eq_right hα, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
    have h2 : kSum n' xi - kSum n' xj = kSum n.val xi - kSum n.val xj := by
      dsimp only [kSum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs_ne : (⟨d + k.val, by omega⟩ : Fin (v + d)) ≠ s := fun h' ↦ by
        have := Fin.mk.inj h'; omega
      simp only [qDigits_apply]
      dsimp only [n']
      rw [qDigit_qShiftDigit_ne (by omega) hs_ne t]
    dsimp only [f]
    rw [mocsMemberEBF_apply, mocsMemberEBF_apply, mocsMemberEBF_apply, mocsMemberEBF_apply]
    change (_ + aSum n' xi + kSum n' xi + _) - (_ + aSum n' xj + kSum n' xj + _) =
      ((_ + aSum n.val xi + kSum n.val xi + _) - (_ + aSum n.val xj + kSum n.val xj + _)) +
        diff * t
    linear_combination h1 + h2
  · let s : Fin (v + d) := ⟨d + k₀.val, by omega⟩
    let diff := qDigit q i (m - v + k₀.val) -
      qDigit q j (m - v + k₀.val)
    refine sum_phaseChar_shift_eq_zero hq s (sub_ne_zero.mpr hne) f fun n t ↦ ?_
    let n' := qShiftDigit q (v + d) n.val s t
    have h1 : aSum n' xi - aSum n' xj = aSum n.val xi - aSum n.val xj := by
      dsimp only [aSum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hs_ne : (⟨α.val, by omega⟩ : Fin (v + d)) ≠ s := fun h' ↦ by
        have := Fin.mk.inj h'; omega
      simp only [qDigits_apply]
      dsimp only [n']
      rw [qDigit_qShiftDigit_ne (by omega) hs_ne t]
    have h2 : kSum n' xi - kSum n' xj = (kSum n.val xi - kSum n.val xj) + diff * t := by
      dsimp only [kSum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin v,
          (qDigits q (v + d) n' ⟨d + k.val, by omega⟩ *
            xi (hiCoord (by omega) k) -
           qDigits q (v + d) n' ⟨d + k.val, by omega⟩ *
            xj (hiCoord (by omega) k)) =
          (qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ *
            xi (hiCoord (by omega) k) -
           qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ *
            xj (hiCoord (by omega) k)) +
          if k = k₀ then diff * t else 0 := by
        intro k
        simp only [qDigits_apply]
        dsimp only [n']
        by_cases hk : k = k₀
        · subst hk
          have hs_eq : d + k.val = s.val := rfl
          rw [hs_eq, qDigit_qShiftDigit_self (by omega) s t, ite_eq_left rfl]
          dsimp only [diff, xi, xj]
          simp only [qDigits_apply, hiCoord_val]
          ring
        · have hs_ne : (⟨d + k.val, by omega⟩ : Fin (v + d)) ≠ s :=
            fun h' ↦ hk (Fin.ext (by have := Fin.mk.inj h'; omega))
          rw [qDigit_qShiftDigit_ne (by omega) hs_ne t,
            ite_eq_right hk, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
    dsimp only [f]
    rw [mocsMemberEBF_apply, mocsMemberEBF_apply, mocsMemberEBF_apply, mocsMemberEBF_apply]
    change (_ + aSum n' xi + kSum n' xi + _) - (_ + aSum n' xj + kSum n' xj + _) =
      ((_ + aSum n.val xi + kSum n.val xi + _) - (_ + aSum n.val xj + kSum n.val xj + _)) +
        diff * t
    linear_combination h1 + h2

/-- For $q \ge 2$, $d' < d$, $1 \le v < m$, a partition $\{I_1, \dots, I_d\}$ of
$\{0, \dots, m - v - 1\}$ with bijections $\pi_\alpha \colon \mathrm{Fin}\,m_\alpha \to I_\alpha$
($m_\alpha \ge 1$), and $u = \sum_{\alpha < d'} m_\alpha + u'$ ($u' < m_{d'+1}$) satisfying the
initial-segment condition that $\pi_\alpha(\beta) < u$ iff $\alpha < d'$ or
($\alpha = d'$ and $\beta < u'$), if $a_{\alpha,\beta}, c \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$b_{\alpha,\beta,k}, c_{s,l}, c_0 \in \mathbb{Z}/q\mathbb{Z}$, $a_m < q$, and $a_k < q$
($1 \le k \le v - 1$), then `mocsCodeSet` forms a $(q^{d'}, q^{v+d}, L)$-MOCS of length
$L = a_m q^{m-1} + \sum_{k=1}^{v-1} a_k q^{m - v + k - 1} + q^u$. -/
theorem theorem_3_6_mocs {q m d d' v u u' topDigit : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hd'd : d' < d) (hv1 : 1 ≤ v) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (hu'lt : u' < len ⟨d', hd'd⟩)
    (hu_eq : u = (∑ α : Fin d, if α.val < d' then len α else 0) + u')
    (hu_cond : ∀ α : Fin d, ∀ β : Fin (len α),
      (π ⟨α, β⟩).val < u ↔ (α.val < d' ∨ (α.val = d' ∧ β.val < u')))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (ha : ∀ α β, IsUnit (a α β))
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q) (hc : IsUnit c)
    (htop_lt : topDigit < q)
    (midDigits : Fin (v - 1) → ℕ) (hmid_lt : ∀ k : Fin (v - 1), midDigits k < q) :
    IsMOCS q (q ^ d') (q ^ (v + d))
      (mocsLength q m v u topDigit midDigits)
      (mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c) := by
  classical
  set L := mocsLength q m v u topDigit midDigits
  have hLm : L < q ^ m := mocsLength_lt_pow hq hd'd hv1 hvm len π hu'lt hu_eq htop_lt
    midDigits hmid_lt
  refine IsMOCS.of_pos ?_ ?_
  · intro p p' hpp'
    rw [setCrossCorr_zero]
    have hex_α : ∃ α₀ : Fin d',
        qDigits q d' p.val α₀ ≠
          qDigits q d' p'.val α₀ := by
      by_contra hall; push Not at hall
      refine hpp' (Fin.ext ?_)
      apply eq_of_qDigit_eq (q := q) (by omega)
      intro k
      by_cases hkd : k < d'
      · have hk' := hall ⟨k, hkd⟩
        simpa only [qDigits_apply] using hk'
      · have hpow : q ^ d' ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le p.isLt hpow),
          qDigit_eq_zero_of_lt (lt_of_lt_of_le p'.isLt hpow)]
    rcases hex_α with ⟨α₀, hα₀⟩
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    let endCoord (α : Fin d') : Fin m :=
      loCoord (π ⟨⟨α.val, Nat.lt_trans α.isLt hd'd⟩,
        ⟨len ⟨α.val, Nat.lt_trans α.isLt hd'd⟩ - 1,
          by have := hlen ⟨α.val, Nat.lt_trans α.isLt hd'd⟩; omega⟩⟩)
    let s₀ := endCoord α₀
    have hs₀_lt_u : s₀.val < u :=
      (hu_cond ⟨α₀.val, Nat.lt_trans α₀.isLt hd'd⟩
        ⟨len ⟨α₀.val, Nat.lt_trans α₀.isLt hd'd⟩ - 1,
          by have := hlen ⟨α₀.val, Nat.lt_trans α₀.isLt hd'd⟩; omega⟩).mpr (Or.inl α₀.isLt)
    have hdvd_L : q ^ (s₀.val + 1) ∣ L := by
      have humv : u < m - v := mocs_u_lt_mv hd'd len π hu'lt hu_eq
      rw [show L = mocsLength q m v u topDigit midDigits from rfl, mocsLength_def]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (by omega)) _)
        (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (by omega)) _))
        (Nat.pow_dvd_pow q (by omega))
    let gTerm (p₀ : Fin (q ^ d')) (x : Fin m → ZMod q) : ZMod q :=
      ∑ α : Fin d', if α = α₀ then 0 else qDigits q d' p₀.val α * x (endCoord α)
    let g : ExtendedBooleanFun q m := fun x ↦ c * gTerm p x - c * gTerm p' x
    have hgTerm : ∀ (p₀ : Fin (q ^ d')) (x y : Fin m → ZMod q),
        (∀ s' : Fin m, s' ≠ s₀ → x s' = y s') → gTerm p₀ x = gTerm p₀ y := by
      intro p₀ x y hxy
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs with hα
      · rfl
      · have hne : endCoord α ≠ s₀ := fun heq ↦
          hα (Fin.ext (Fin.mk.inj (Sigma.ext_iff.mp (π.injective (loCoord_inj heq))).1))
        rw [hxy _ hne]
    have hg : ∀ x y : Fin m → ZMod q, (∀ s' : Fin m, s' ≠ s₀ → x s' = y s') → g x = g y := by
      intro x y hxy; dsimp only [g]; rw [hgTerm p x y hxy, hgTerm p' x y hxy]
    let coeff := c * (qDigits q d' p.val α₀ -
      qDigits q d' p'.val α₀)
    have hcoeff : coeff ≠ 0 := by
      dsimp only [coeff]
      exact hc.mul_right_eq_zero.not.mpr (sub_ne_zero.mpr hα₀)
    have hsplit_lin : ∀ (p₀ : Fin (q ^ d')) (x : Fin m → ZMod q),
        (∑ α : Fin d', qDigits q d' p₀.val α * x (endCoord α)) =
        qDigits q d' p₀.val α₀ * x s₀ + gTerm p₀ x := by
      intro p₀ x
      have h1 : (∑ α : Fin d', qDigits q d' p₀.val α * x (endCoord α)) =
          (∑ α : Fin d', if α = α₀ then
            qDigits q d' p₀.val α * x (endCoord α) else 0) + gTerm p₀ x := by
        dsimp only [gTerm]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; split_ifs <;> simp
      rw [h1]; simp [Finset.sum_ite_eq', s₀]
    have hseq_eq : ∀ i : Fin L,
        (mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c p n i -
         mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c p' n i) =
        ebfSeq q m L (fun x ↦ coeff * x s₀ + g x) i := by
      intro i
      rw [mocsCodeSet_apply, mocsCodeSet_apply, ebfSeq_apply,
        ebfSeq_apply, ebfSeq_apply,
        mocsMemberEBF_apply, mocsMemberEBF_apply]
      change _ + _ + _ + c * (∑ α : Fin d',
          qDigits q d' p.val α *
            qDigits q m i.val (endCoord α)) -
        (_ + _ + _ + c * (∑ α : Fin d',
          qDigits q d' p'.val α *
            qDigits q m i.val (endCoord α))) =
        coeff * qDigits q m i.val s₀ +
          (c * gTerm p (qDigits q m i.val) -
           c * gTerm p' (qDigits q m i.val))
      rw [hsplit_lin p, hsplit_lin p']; dsimp only [coeff]; ring
    simp_rw [hseq_eq]
    exact sum_phaseChar_ebfSeq_eq_zero (by omega) (le_of_lt hLm) s₀ hdvd_L
      coeff hcoeff g hg
  · intro p p' τ hτ0 hτL
    rw [setCrossCorr_def]
    let τ' := τ.toNat
    have hτeq : τ = (τ' : ℤ) := by omega
    have hτ'0 : 0 < τ' := by omega
    have hτ'L : τ' < L := by omega
    rw [hτeq]
    let eval : Fin (q ^ d') → Fin (q ^ (v + d)) → ℕ → ZMod q := fun p₀ n₀ i ↦
      mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p₀ n₀
        (qDigits q m i)
    have hterm_n : ∀ n : Fin (q ^ (v + d)),
        aperiodicCrossCorr q (mocsLength q m v u topDigit midDigits)
          (mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c p n)
          (mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c p' n)
          (τ' : ℤ) =
        ∑ i ∈ Finset.range (L - τ'),
          phaseChar q (eval p n i - eval p' n (i + τ')) := by
      intro n
      rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg τ')]
      have hto : (τ' : ℤ).toNat = τ' := rfl
      refine Finset.sum_congr (by rw [hto]) fun i hi_mem ↦ ?_
      split_ifs with hiL
      · rw [mocsCodeSet_apply, mocsCodeSet_apply,
          ebfSeq_apply, ebfSeq_apply]; rfl
      · exfalso; rw [Finset.mem_range] at hi_mem; omega
    simp_rw [hterm_n]
    let P : ℕ → Prop := fun i ↦
      (∀ α : Fin d, qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q (i + τ') (π ⟨α, ⟨0, hlen α⟩⟩).val) ∧
      (∀ k : Fin v, qDigit q i (m - v + k.val) =
        qDigit q (i + τ') (m - v + k.val))
    let S₁ := (Finset.range (L - τ')).filter (fun i ↦ ¬ P i)
    let S₂ := (Finset.range (L - τ')).filter P
    have hsplit_i : ∀ n : Fin (q ^ (v + d)),
        (∑ i ∈ Finset.range (L - τ'),
          phaseChar q (eval p n i - eval p' n (i + τ'))) =
        (∑ i ∈ S₁, phaseChar q (eval p n i - eval p' n (i + τ'))) +
        (∑ i ∈ S₂, phaseChar q (eval p n i - eval p' n (i + τ'))) :=
      fun _ ↦ (Finset.sum_filter_not_add_sum_filter (Finset.range (L - τ')) P _).symm
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hsum1 : (∑ n : Fin (q ^ (v + d)), ∑ i ∈ S₁,
        phaseChar q (eval p n i - eval p' n (i + τ'))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hnot : ¬ P i := hi.2
      dsimp only [P] at hnot; push Not at hnot
      have hcase1 : (∃ α : Fin d,
          qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val ≠
            qDigit q (i + τ') (π ⟨α, ⟨0, hlen α⟩⟩).val) ∨
          (∃ k : Fin v,
            qDigit q i (m - v + k.val) ≠
              qDigit q (i + τ') (m - v + k.val)) := by
        by_cases hall : ∀ α : Fin d,
            qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
              qDigit q (i + τ') (π ⟨α, ⟨0, hlen α⟩⟩).val
        · exact Or.inr (hnot hall)
        · push Not at hall; exact Or.inl hall
      exact mocs_case1_sum_eq_zero hq hd'd hvm len hlen π a b h c₀ c p p' i (i + τ') hcase1
    have hsum2 : (∑ n : Fin (q ^ (v + d)), ∑ i ∈ S₂,
        phaseChar q (eval p n i - eval p' n (i + τ'))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      let hfd_of : ∀ i ∈ S₂, Σ' p₀ : (Σ α : Fin d, Fin (len α)),
          0 < p₀.2.val ∧
          (∀ α : Fin d, α < p₀.1 → ∀ β : Fin (len α),
            qDigit q i (π ⟨α, β⟩).val =
              qDigit q (i + τ') (π ⟨α, β⟩).val) ∧
          (∀ β : Fin (len p₀.1), β < p₀.2 →
            qDigit q i (π ⟨p₀.1, β⟩).val =
              qDigit q (i + τ') (π ⟨p₀.1, β⟩).val) ∧
          qDigit q i (π p₀).val ≠
            qDigit q (i + τ') (π p₀).val := fun i hi ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact mocsFirstDiff hq hvm len hlen π i (i + τ') (by omega)
          (lt_trans (by omega) hLm) (lt_trans (by omega) hLm) hi.2.1 hi.2.2
      let sStarOf (i : ℕ) (hi : i ∈ S₂) : Fin m :=
        mocsPrevCoord (m := m) len π (hfd_of i hi).1 (hfd_of i hi).2.1
      have hagree_star_of : ∀ (i : ℕ) (hi : i ∈ S₂),
          qDigit q i (sStarOf i hi).val =
            qDigit q (i + τ') (sStarOf i hi).val := fun i hi ↦ by
        have hi_mem := hi; rw [Finset.mem_filter, Finset.mem_range] at hi_mem
        exact mocsFirstDiff_agree_prev hq hvm len hlen π i (i + τ') (by omega)
          (lt_trans (by omega) hLm) (lt_trans (by omega) hLm) hi_mem.2.1 hi_mem.2.2
      let base : ℕ → ℕ := fun i ↦
        if hi : i ∈ S₂ then
          qShiftDigit q m i (sStarOf i hi)
            (-(qDigit q i (sStarOf i hi).val))
        else 0
      let S2_zero := S₂.filter (fun i ↦ base i = i)
      have hshift_mem : ∀ (i : ℕ) (hi : i ∈ S₂) (t : ZMod q),
          qShiftDigit q m i (sStarOf i hi) t ∈ S₂ := by
        intro i hi t
        set fd := hfd_of i hi
        set s_star := sStarOf i hi
        have hi_mem := hi; rw [Finset.mem_filter, Finset.mem_range] at hi_mem
        rcases hi_mem with ⟨hiL, ⟨hagree_lo, hagree_hi⟩⟩
        let j := i + τ'
        have hagree_star : qDigit q i s_star.val =
            qDigit q j s_star.val := hagree_star_of i hi
        have hj'_eq : qShiftDigit q m j s_star t =
            qShiftDigit q m i s_star t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            (lt_trans (by omega) hLm) (lt_trans (by omega) hLm) s_star hagree_star t
          omega
        have hj'_lt : qShiftDigit q m j s_star t < L :=
          mocs_case2_shift_lt hq hd'd hv1 hvm len π hu'lt hu_eq hu_cond htop_lt midDigits
            hmid_lt i j (by omega) (by omega) hagree_hi fd.1.1 fd.1.2 fd.2.1 fd.2.2.2.2 t
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ⟨fun α ↦ ?_, fun k ↦ ?_⟩⟩
        · rw [← hj'_eq]
          by_cases hα : loCoord (m := m) (π ⟨α, ⟨0, hlen α⟩⟩) = s_star
          · have hval : (π ⟨α, ⟨0, hlen α⟩⟩).val = s_star.val :=
              congrArg (Fin.val : Fin m → ℕ) hα
            rw [hval, qDigit_qShiftDigit_self (by omega),
              qDigit_qShiftDigit_self (by omega), hagree_star]
          · change qDigit q _ (loCoord (m := m) (π ⟨α, ⟨0, hlen α⟩⟩)).val =
              qDigit q _ (loCoord (m := m) (π ⟨α, ⟨0, hlen α⟩⟩)).val
            rw [qDigit_qShiftDigit_ne (by omega) hα,
              qDigit_qShiftDigit_ne (by omega) hα]
            exact hagree_lo α
        · rw [← hj'_eq]
          have hne : hiCoord (by omega) k ≠ s_star := (loCoord_ne_hiCoord (by omega) _ k).symm
          change qDigit q _ (hiCoord (by omega) k).val =
            qDigit q _ (hiCoord (by omega) k).val
          rw [qDigit_qShiftDigit_ne (by omega) hne,
            qDigit_qShiftDigit_ne (by omega) hne]
          exact hagree_hi k
      have hshift_fd : ∀ (i : ℕ) (hi : i ∈ S₂) (t : ZMod q),
          (hfd_of (qShiftDigit q m i (sStarOf i hi) t)
            (hshift_mem i hi t)).1 = (hfd_of i hi).1 := by
        intro i hi t
        have hi_mem := hi; rw [Finset.mem_filter, Finset.mem_range] at hi_mem
        have hi'_mem := hshift_mem i hi t; rw [Finset.mem_filter, Finset.mem_range] at hi'_mem
        have hj'_eq : qShiftDigit q m (i + τ') (sStarOf i hi) t =
            qShiftDigit q m i (sStarOf i hi) t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            (lt_trans (by omega) hLm) (lt_trans (by omega) hLm)
            (sStarOf i hi) (hagree_star_of i hi) t
          omega
        exact mocs_firstDiff_shift_invariant hq hvm len hlen π i (i + τ')
          (qShiftDigit q m i (sStarOf i hi) t)
          (qShiftDigit q m i (sStarOf i hi) t + τ')
          (by omega) (lt_trans (by omega) hLm) (lt_trans (by omega) hLm)
          hi_mem.2.1 hi_mem.2.2
          (by omega) (lt_trans (by have := hi'_mem.1; omega) hLm)
          (lt_trans (by have := hi'_mem.1; omega) hLm)
          hi'_mem.2.1 hi'_mem.2.2 t rfl hj'_eq.symm
      have hfd_congr : ∀ {x y : ℕ} (hx : x ∈ S₂) (hy : y ∈ S₂),
          x = y → (hfd_of x hx).1 = (hfd_of y hy).1 := by
        rintro x y hx hy rfl; rfl
      have hbase_mem : ∀ i ∈ S₂, base i ∈ S2_zero := by
        intro i hi
        dsimp only [S2_zero]; rw [Finset.mem_filter]
        have hbase_eq : base i = qShiftDigit q m i (sStarOf i hi)
            (-(qDigit q i (sStarOf i hi).val)) := by
          dsimp only [base]; rw [dite_true hi]
        have hbS2 : base i ∈ S₂ := hbase_eq ▸ hshift_mem i hi _
        refine ⟨hbS2, ?_⟩
        dsimp only [base]; rw [dite_true hbS2]
        have hfd' : (hfd_of (base i) hbS2).1 = (hfd_of i hi).1 :=
          (hfd_congr hbS2 (hshift_mem i hi _) hbase_eq).trans
            (hshift_fd i hi (-(qDigit q i (sStarOf i hi).val)))
        have hcoord : sStarOf (base i) hbS2 = sStarOf i hi := mocsPrevCoord_congr hfd'
        have hdig_b : qDigit q (base i) (sStarOf i hi).val = 0 := by
          rw [hbase_eq, qDigit_qShiftDigit_self (by omega), add_neg_cancel]
        have hb_m : base i < q ^ m := by rw [Finset.mem_filter, Finset.mem_range] at hbS2; omega
        rw [hcoord, hdig_b, neg_zero, qShiftDigit_zero hb_m]
      have hleft_inv : ∀ i (hi : i ∈ S₂),
          (if hx : base i ∈ S₂ then
            qShiftDigit q m (base i) (sStarOf (base i) hx)
              (if hi' : i ∈ S₂ then qDigit q i (sStarOf i hi').val else 0)
           else 0) = i := by
        intro i hi
        have hbS2 : base i ∈ S₂ := (Finset.mem_filter.mp (hbase_mem i hi)).1
        rw [dite_true hbS2, dite_true hi]
        have hbi_eq : base i = qShiftDigit q m i (sStarOf i hi)
            (-(qDigit q i (sStarOf i hi).val)) := by
          dsimp only [base]; rw [dite_true hi]
        have hfd' : (hfd_of (base i) hbS2).1 = (hfd_of i hi).1 :=
          (hfd_congr hbS2 (hshift_mem i hi _) hbi_eq).trans
            (hshift_fd i hi (-(qDigit q i (sStarOf i hi).val)))
        have hcoord : sStarOf (base i) hbS2 = sStarOf i hi := mocsPrevCoord_congr hfd'
        have hi_m : i < q ^ m := by rw [Finset.mem_filter, Finset.mem_range] at hi; omega
        rw [hcoord, hbi_eq, qShiftDigit_add (by omega), neg_add_cancel,
          qShiftDigit_zero hi_m]
      have hbij : ∑ i ∈ S₂,
          phaseChar q (eval p n i - eval p' n (i + τ')) =
          ∑ x ∈ S2_zero ×ˢ (Finset.univ : Finset (ZMod q)),
            phaseChar q
              (eval p n (if hx : x.1 ∈ S₂ then
                qShiftDigit q m x.1 (sStarOf x.1 hx) x.2 else 0) -
               eval p' n ((if hx : x.1 ∈ S₂ then
                qShiftDigit q m x.1 (sStarOf x.1 hx) x.2 else 0) + τ')) := by
        refine Finset.sum_bij'
          (fun i _ ↦ (base i,
            if hi : i ∈ S₂ then qDigit q i (sStarOf i hi).val else 0))
          (fun x _ ↦ if hx : x.1 ∈ S₂ then
            qShiftDigit q m x.1 (sStarOf x.1 hx) x.2 else 0)
          (fun i hi ↦ Finset.mem_product.mpr ⟨hbase_mem i hi, Finset.mem_univ _⟩)
          (fun x hx ↦ by
            rw [Finset.mem_product, Finset.mem_filter] at hx
            rw [dite_true hx.1.1]; exact hshift_mem x.1 hx.1.1 x.2)
          (fun i hi ↦ hleft_inv i hi) ?_ (fun i hi ↦ by dsimp only; rw [hleft_inv i hi])
        intro x hx
        rw [Finset.mem_product, Finset.mem_filter] at hx
        rcases hx with ⟨⟨hxS2, hx_base⟩, _⟩
        rw [dite_true hxS2]
        set y := qShiftDigit q m x.1 (sStarOf x.1 hxS2) x.2
        have hyS2 : y ∈ S₂ := hshift_mem x.1 hxS2 x.2
        rw [dite_true hyS2]
        have hcoord : sStarOf y hyS2 = sStarOf x.1 hxS2 :=
          mocsPrevCoord_congr (hshift_fd x.1 hxS2 x.2)
        have hy_dig : qDigit q y (sStarOf x.1 hxS2).val = x.2 := by
          dsimp only [y]; rw [qDigit_qShiftDigit_self (by omega)]
          have h1 := congrArg (fun z ↦ qDigit q z (sStarOf x.1 hxS2).val)
            hx_base
          have hxb : base x.1 = qShiftDigit q m x.1 (sStarOf x.1 hxS2)
              (-(qDigit q x.1 (sStarOf x.1 hxS2).val)) := by
            dsimp only [base]; rw [dite_true hxS2]
          rw [hxb, qDigit_qShiftDigit_self (by omega), add_neg_cancel] at h1
          rw [← h1, zero_add]
        have hbase_y : base y = x.1 := by
          dsimp only [base]; rw [dite_true hyS2, hcoord, hy_dig]; dsimp only [y]
          have hx_m : x.1 < q ^ m := by rw [Finset.mem_filter, Finset.mem_range] at hxS2; omega
          rw [qShiftDigit_add (by omega), add_neg_cancel,
            qShiftDigit_zero hx_m]
        ext
        · exact hbase_y
        · rw [hcoord, hy_dig]
      rw [hbij, Finset.sum_product]
      refine Finset.sum_eq_zero fun i₀ hi₀ ↦ ?_
      rw [Finset.mem_filter] at hi₀; rcases hi₀ with ⟨hi₀S2, _⟩
      set fd := hfd_of i₀ hi₀S2
      set s_star := sStarOf i₀ hi₀S2
      have hi₀_mem := hi₀S2; rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
      have hs_lt : fd.1.2.val - 1 < len fd.1.1 - 1 := by
        have := fd.2.1; have := fd.1.2.isLt; omega
      let coeff := a fd.1.1 ⟨fd.1.2.val - 1, hs_lt⟩ *
        (qDigit q i₀ (π fd.1).val -
         qDigit q (i₀ + τ') (π fd.1).val)
      have hcoeff : coeff ≠ 0 := by
        rcases ha fd.1.1 ⟨fd.1.2.val - 1, hs_lt⟩ with ⟨u_a, hu_a⟩
        dsimp only [coeff]; rw [← hu_a]; simp [sub_eq_zero, fd.2.2.2.2]
      have hterm_t : ∀ t : ZMod q,
          phaseChar q
            (eval p n (if hx : i₀ ∈ S₂ then
              qShiftDigit q m i₀ (sStarOf i₀ hx) t else 0) -
             eval p' n ((if hx : i₀ ∈ S₂ then
              qShiftDigit q m i₀ (sStarOf i₀ hx) t else 0) + τ')) =
          phaseChar q (eval p n i₀ - eval p' n (i₀ + τ')) *
            phaseChar q (coeff * t) := by
        intro t
        rw [dite_true hi₀S2]
        have hj'_eq : qShiftDigit q m (i₀ + τ') s_star t =
            qShiftDigit q m i₀ s_star t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            (lt_trans (by omega) hLm) (lt_trans (by omega) hLm) s_star (hagree_star_of i₀ hi₀S2) t
          omega
        rw [← hj'_eq]; dsimp only [eval]
        have hdiff := mocs_case2_diff hq hd'd hvm len hlen π a b h c₀ c p p' n
          i₀ (i₀ + τ') hi₀_mem.2.2 fd.1.1 fd.1.2 fd.2.1 fd.2.2.2.1 t
        change mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n
            (qDigits q m (qShiftDigit q m i₀ s_star t)) -
           mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n
            (qDigits q m
              (qShiftDigit q m (i₀ + τ') s_star t)) =
          (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n
            (qDigits q m i₀) -
           mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n
            (qDigits q m (i₀ + τ'))) + t * coeff at hdiff
        rw [hdiff, phaseChar_add, mul_comm t coeff]
      simp_rw [hterm_t, ← Finset.mul_sum]
      rw [sum_phaseChar_mul_eq_zero hcoeff, mul_zero]
    rw [hsum1, hsum2, add_zero]

/-- When $q = 2$, $a_m = 1$, and $a_k = 0$ for all $1 \le k \le v - 1$, `mocsLength` specializes
to the binary length $2^{m-1} + 2^u$. -/
theorem remark_3_7_binary_length (m v u : ℕ) :
    mocsLength 2 m v u 1 (fun _ ↦ 0) = 2 ^ (m - 1) + 2 ^ u := by
  simp [mocsLength_def]

/-- Binary non-power-of-two MOCS specialization: setting $q = 2$, $a_m = 1$, $a_k = 0$, and unit
coefficients equal to $1$ in `mocsCodeSet` yields a binary $(2^{d'}, 2^{v+d}, 2^{m-1} + 2^u)$-MOCS.
-/
theorem remark_3_7_binary_mocs {m d d' v u u' : ℕ}
    (hd'd : d' < d) (hv1 : 1 ≤ v) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (hu'lt : u' < len ⟨d', hd'd⟩)
    (hu_eq : u = (∑ α : Fin d, if α.val < d' then len α else 0) + u')
    (hu_cond : ∀ α : Fin d, ∀ β : Fin (len α),
      (π ⟨α, β⟩).val < u ↔ (α.val < d' ∨ (α.val = d' ∧ β.val < u')))
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod 2)
    (h : Fin m → Fin 1 → ZMod 2) (c₀ : ZMod 2) :
    IsMOCS 2 (2 ^ d') (2 ^ (v + d)) (2 ^ (m - 1) + 2 ^ u)
      (fun p n i ↦
        mocsCodeSet 2 m d d' v u 1 (fun _ ↦ 0) hd'd hvm len hlen π
          (fun _ _ ↦ 1) b h c₀ 1 p n
          ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (remark_3_7_binary_length m v u).symm⟩) := by
  have hthm := theorem_3_6_mocs (q := 2) (m := m) (d := d) (d' := d') (v := v) (u := u)
    (u' := u') (topDigit := 1) (le_refl 2) hd'd hv1 hvm len hlen π hu'lt
    hu_eq hu_cond (fun _ _ ↦ 1) (fun _ _ ↦ isUnit_one) b h c₀ 1 isUnit_one
    Nat.one_lt_two (fun _ ↦ 0) (fun _ ↦ Nat.zero_lt_two)
  have hcast : ∀ (L : ℕ) (hL : L = 2 ^ (m - 1) + 2 ^ u)
      (S : Fin (2 ^ d') → Fin (2 ^ (v + d)) → Fin L → ZMod 2),
      IsMOCS 2 (2 ^ d') (2 ^ (v + d)) L S →
      IsMOCS 2 (2 ^ d') (2 ^ (v + d)) (2 ^ (m - 1) + 2 ^ u)
        (fun p n i ↦ S p n ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hL.symm⟩) := by
    rintro L rfl S hS; exact hS
  exact hcast _ (remark_3_7_binary_length m v u) _ hthm

/-- Lexicographic coordinate bijection `(Σ _ : Fin 2, Fin 2) ≃ Fin 4` mapping `(α, β)` to
`2 α + β`. -/
def example38Equiv : (Σ _ : Fin 2, Fin 2) ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun s := ⟨⟨s.val / 2, by omega⟩, ⟨s.val % 2, by omega⟩⟩
  left_inv := by rintro ⟨α, β⟩; fin_cases α <;> fin_cases β <;> decide
  right_inv s := by fin_cases s <;> decide

/-- Explicit ternary $(3, 27, 108)$-MOCS obtained from `mocsCodeSet` at $q = 3$, $m = 5$, $v = 1$,
$d = 2$, $d' = 1$, $m_1 = m_2 = 2$, $(\pi_1(1),\pi_1(2),\pi_2(1),\pi_2(2)) = (1, 2, 3, 4)$,
$u = 3$ ($u' = 1$), and all coefficients equal to $1$. -/
def example38MOCS : Fin 3 → Fin 27 → Fin 108 → ZMod 3 :=
  fun p n i ↦
    mocsCodeSet 3 5 2 1 1 3 1 (fun _ ↦ 0) (by decide) (by decide)
      (fun _ ↦ 2) (fun _ ↦ by decide) example38Equiv
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) 1 1
      ⟨p.val, Nat.lt_of_lt_of_eq p.isLt (by decide)⟩
      ⟨n.val, Nat.lt_of_lt_of_eq n.isLt (by decide)⟩
      ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by decide)⟩

/-- Verification that `example38MOCS` is a ternary $(3, 27, 108)$-MOCS of length $L = 108$. -/
theorem example_3_8_mocs : IsMOCS 3 3 27 108 example38MOCS := by
  have hu_cond : ∀ α : Fin 2, ∀ β : Fin 2,
      (example38Equiv ⟨α, β⟩).val < 3 ↔ (α.val < 1 ∨ (α.val = 1 ∧ β.val < 1)) := by
    intro α β; fin_cases α <;> fin_cases β <;> decide
  have hthm := theorem_3_6_mocs (q := 3) (m := 5) (d := 2) (d' := 1) (v := 1) (u := 3) (u' := 1)
    (topDigit := 1) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ 2) (fun _ ↦ by decide) example38Equiv (by decide) (by decide) hu_cond
    (fun _ _ ↦ 1) (fun _ _ ↦ isUnit_one) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) 1 1 isUnit_one
    (by decide) (fun _ ↦ 0) (fun k ↦ Fin.elim0 k)
  have hcast : ∀ (M N L : ℕ) (hM : M = 3) (hN : N = 27) (hL : L = 108)
      (S : Fin M → Fin N → Fin L → ZMod 3),
      IsMOCS 3 M N L S →
      IsMOCS 3 3 27 108 (fun p n i ↦ S
        ⟨p.val, Nat.lt_of_lt_of_eq p.isLt hM.symm⟩
        ⟨n.val, Nat.lt_of_lt_of_eq n.isLt hN.symm⟩
        ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hL.symm⟩) := by
    rintro M N L rfl rfl rfl S hS; exact hS
  exact hcast _ _ _ (by decide) (by decide) (by decide) _ hthm

end Section3MOCS

end Papers.arxiv_2308_04676
