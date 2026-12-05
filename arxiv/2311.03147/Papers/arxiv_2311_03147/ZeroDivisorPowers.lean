module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amal S. Alali, Shahbaz Ali, Muhammad Adnan,
   Delfim F. M. Torres, "On Sharp Bounds of Local Fractional Metric Dimension for Certain
   Symmetrical Algebraic Structure Graphs", arXiv:2311.03147 (v1),
   https://arxiv.org/abs/2311.03147, DOI: https://doi.org/10.3390/sym15101911. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03147.ZeroDivisor

/-!
# General Prime-Power and Bipartite Classifications for Theorem 7 (`arXiv:2311.03147v1`)

This module completes the formalization and repair of Section 4 (Theorem 7, `\label{mt:02}`,
`lines 1429–1498`) and the corresponding asymptotic entry in Section 6 Table 1 (`line 1740`) of
`arXiv:2311.03147v1` on `SimpleGraph.zeroDivisorGraph (ZMod n)`:

1. **Exact `n = kp` classification (`line 1449`)**: `theorem7_zeroDivisor_kp_eq_one_iff` proves that
   for every odd prime `p ≥ 3` and every integer `k ≥ 3`,
   `(SimpleGraph.zeroDivisorGraph (ZMod (k * p))).localFracMetricDim = 1` if and only if
   `k` is a prime `≠ p`, `k = 4`, or `k = p = 3` (exhibiting an explicit triangle in every
   remaining composite case when `k ≠ p`, and invoking `theorem7_zeroDivisor_prime_sq` when
   `k = p ≥ 5`).
2. **General prime-power exact formulas (`n = p ^ k`, `k ≥ 2`, `line 1450` and Table 1
   `line 1740`)**: `theorem7_zeroDivisor_prime_pow_even`, `theorem7_zeroDivisor_prime_pow_odd`,
   and `theorem7_zeroDivisor_prime_pow` prove for every prime `p ≥ 3` and every exponent `k ≥ 2`:
   * `ldim_f(G(ℤ_{p^k})) = (p ^ (k / 2) - 1) / 2` when `k` is even, and
   * `ldim_f(G(ℤ_{p^k})) = p ^ ((k - 1) / 2) / 2` when `k` is odd.

## Main declarations

* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_kp_eq_one_iff`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_prime_pow_even`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_prime_pow_odd`
* `Papers.arxiv_2311_03147.theorem7_zeroDivisor_prime_pow`

## Formalization notes

* Section 4, Theorem 7 (`lines 1449–1450`) and Section 6 (`Table 1`, `line 1740`):
  * For `n = kp` (`p > 2` prime, `k > 2`), `G(ℤ_{kp})` satisfies `ldim_f = 1` iff `k` is a prime
    `≠ p`, `k = 4`, or `k = p = 3`.
  * For `n = p^k` (`p > 3` prime, `k ≥ 2`), the proof claims `|R{α, β}| = 2` for
    every edge and `ldim_f(G(ℤ_{p^k})) = (p^{k-1} - 1) / 2`, which holds at `k = 2` (`(p - 1)/2`)
    but fails for every `k ≥ 3`; the exact value for all `p ≥ 3, k ≥ 2` is `(p^{k/2} - 1) / 2`
    when `k` is even and `p^{(k-1)/2} / 2` when `k` is odd.
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### 1. Complete `n = kp` (`p ≥ 3`, `k ≥ 3`) characterization for Theorem 7 -/

section TheoremSevenIff

private lemma localFracMetricDim_zmod_congr {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n = m) :
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype n hn)
      (SimpleGraph.zeroDivisorGraph (ZMod n)) =
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype m hm)
      (SimpleGraph.zeroDivisorGraph (ZMod m)) := by
  subst hnm
  congr 1

private lemma zd_three_half_le_of_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    (3 : ℝ) / 2 ≤ G.localFracMetricDim := by
  classical
  have h_edist_le : ∀ v x z : V, G.Adj x z → G.edist v x ≤ G.edist v z + 1 := fun v x z hxz ↦ by
    simpa [SimpleGraph.edist_eq_one_iff_adj.mpr hxz.symm] using
      SimpleGraph.edist_triangle (G := G) (u := v) (v := z) (w := x)
  have h_tri : ∀ v : V,
      G.edist v a = G.edist v b ∨ G.edist v b = G.edist v c ∨ G.edist v a = G.edist v c := by
    intro v
    have h1 := h_edist_le v a b hab; have h2 := h_edist_le v b a hab.symm
    have h3 := h_edist_le v b c hbc; have h4 := h_edist_le v c b hbc.symm
    have h5 := h_edist_le v a c hac; have h6 := h_edist_le v c a hac.symm
    rcases eq_or_ne (G.edist v a) ⊤ with ha | ha
    · rw [ha] at h1
      have hb : G.edist v b = ⊤ := by
        by_contra hb; lift G.edist v b to ℕ using hb with db; simp at h1
      exact Or.inl (ha.trans hb.symm)
    · lift G.edist v a to ℕ using ha with da
      have hb_ne : G.edist v b ≠ ⊤ := fun hb ↦ by rw [hb] at h2; simp at h2
      have hc_ne : G.edist v c ≠ ⊤ := fun hc ↦ by rw [hc] at h6; simp at h6
      lift G.edist v b to ℕ using hb_ne with db
      lift G.edist v c to ℕ using hc_ne with dc
      norm_cast at h1 h2 h3 h4 h5 h6
      rcases (by omega : da = db ∨ db = dc ∨ da = dc) with h | h | h
      · exact Or.inl (congrArg Nat.cast h)
      · exact Or.inr (Or.inl (congrArg Nat.cast h))
      · exact Or.inr (Or.inr (congrArg Nat.cast h))
  refine G.le_localFracMetricDim_of_forall fun ζ hζ ↦ ?_
  let R1 := G.localResolvingFinset s(a, b)
  let R2 := G.localResolvingFinset s(b, c)
  let R3 := G.localResolvingFinset s(a, c)
  have hsum_eq : ∀ T : Finset V, (∑ v : V, if v ∈ T then ζ v else 0) = ∑ v ∈ T, ζ v := fun T ↦ by
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext v; simp
    rw [← Finset.sum_filter, hfilt]
  have hsum1 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R1 then ζ v else 0 :=
    (hsum_eq R1).symm ▸ hζ.one_le_sum ⟨s(a, b), hab⟩
  have hsum2 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R2 then ζ v else 0 :=
    (hsum_eq R2).symm ▸ hζ.one_le_sum ⟨s(b, c), hbc⟩
  have hsum3 : (1 : ℝ) ≤ ∑ v : V, if v ∈ R3 then ζ v else 0 :=
    (hsum_eq R3).symm ▸ hζ.one_le_sum ⟨s(a, c), hac⟩
  have hnot_mem : ∀ {v x y : V}, G.edist v x = G.edist v y →
      v ∉ G.localResolvingFinset s(x, y) := fun {v x y} h hm ↦ by
    simp only [SimpleGraph.mem_localResolvingFinset_iff,
      SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff] at hm
    exact hm h
  have hpt : ∀ v : V,
      (if v ∈ R1 then ζ v else 0) + (if v ∈ R2 then ζ v else 0) +
        (if v ∈ R3 then ζ v else 0) ≤ 2 * ζ v := fun v ↦ by
    have hv0 : 0 ≤ ζ v := hζ.nonneg v
    rcases h_tri v with h | h | h
    · simp only [R1, hnot_mem h, ↓reduceIte, zero_add]; split_ifs <;> linarith
    · simp only [R2, hnot_mem h, ↓reduceIte, add_zero]; split_ifs <;> linarith
    · simp only [R3, hnot_mem h, ↓reduceIte, add_zero]; split_ifs <;> linarith
  have htot : (3 : ℝ) ≤ 2 * ∑ v : V, ζ v := by
    calc (3 : ℝ) ≤ (∑ v : V, if v ∈ R1 then ζ v else 0) +
          (∑ v : V, if v ∈ R2 then ζ v else 0) +
          (∑ v : V, if v ∈ R3 then ζ v else 0) := by linarith
      _ = ∑ v : V, ((if v ∈ R1 then ζ v else 0) + (if v ∈ R2 then ζ v else 0) +
            (if v ∈ R3 then ζ v else 0)) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ v : V, 2 * ζ v := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = 2 * ∑ v : V, ζ v := by rw [← Finset.mul_sum]
  linarith

private lemma zd_ne_one_of_triangle_nat {n a b c : ℕ} [NeZero n]
    (ha1 : 1 < Nat.gcd a n) (ha2 : Nat.gcd a n < n) (hal : a < n)
    (hb1 : 1 < Nat.gcd b n) (hb2 : Nat.gcd b n < n) (hbl : b < n)
    (hc1 : 1 < Nat.gcd c n) (hc2 : Nat.gcd c n < n) (hcl : c < n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hmab : n ∣ a * b) (hmbc : n ∣ b * c) (hmac : n ∣ a * c) :
    @SimpleGraph.localFracMetricDim _ (zmodZeroDivisorsFintype n (NeZero.ne n))
      (SimpleGraph.zeroDivisorGraph (ZMod n)) ≠ 1 := by
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod n)) :=
    zmodZeroDivisorsFintype n (NeZero.ne n)
  let va : Ring.nonZeroZeroDivisors (ZMod n) :=
    ⟨(a : ZMod n), ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
      ⟨by rwa [ZMod.val_natCast_of_lt hal], by rwa [ZMod.val_natCast_of_lt hal]⟩⟩
  let vb : Ring.nonZeroZeroDivisors (ZMod n) :=
    ⟨(b : ZMod n), ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
      ⟨by rwa [ZMod.val_natCast_of_lt hbl], by rwa [ZMod.val_natCast_of_lt hbl]⟩⟩
  let vc : Ring.nonZeroZeroDivisors (ZMod n) :=
    ⟨(c : ZMod n), ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
      ⟨by rwa [ZMod.val_natCast_of_lt hcl], by rwa [ZMod.val_natCast_of_lt hcl]⟩⟩
  have hadj_of : ∀ {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hdvd : n ∣ x * y)
      {vx vy : Ring.nonZeroZeroDivisors (ZMod n)},
      vx.1 = (x : ZMod n) → vy.1 = (y : ZMod n) →
      (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj vx vy := by
    intro x y hx hy hxy hdvd vx vy hvx hvy
    have hne : vx ≠ vy := fun h ↦ by
      have hv := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod n) ↦ z.1.val) h
      rw [hvx, hvy, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
      exact hxy hv
    rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hne, hvx, hvy, ZMod.val_natCast_of_lt hx,
      ZMod.val_natCast_of_lt hy]
    exact hdvd
  have h32 := zd_three_half_le_of_triangle
    (hadj_of hal hbl hab hmab (vx := va) (vy := vb) rfl rfl)
    (hadj_of hbl hcl hbc hmbc (vx := vb) (vy := vc) rfl rfl)
    (hadj_of hal hcl hac hmac (vx := va) (vy := vc) rfl rfl)
  linarith

/-- **Theorem 7, `n = kp` complete characterization** (`\label{mt:02}`, `line 1449`): for any
odd prime `p ≥ 3` and `k ≥ 3`, `G(ℤ_{kp})` has `ldim_f = 1` iff `k` is a prime `≠ p`, `k = 4`,
or `k = p = 3`. -/
theorem theorem7_zeroDivisor_kp_eq_one_iff {k p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 3 ≤ k) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (k * p) (mul_ne_zero (by omega) hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (k * p))) = 1 ↔
      (k.Prime ∧ k ≠ p) ∨ k = 4 ∨ (k = 3 ∧ p = 3) := by
  have : NeZero (k * p) := ⟨mul_ne_zero (by omega) hp.ne_zero⟩
  constructor
  · intro h1
    by_contra hnot
    simp only [not_or, not_and] at hnot
    obtain ⟨hkp_not, hk4, h33⟩ := hnot
    by_cases heq : k = p
    · rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | hp5
      · exact h33 heq rfl
      · exact absurd hp (by decide)
      · have hsq := theorem7_zeroDivisor_prime_sq hp hp3
        rw [localFracMetricDim_zmod_congr (mul_ne_zero (by omega) hp.ne_zero)
          (pow_ne_zero 2 hp.ne_zero) (by rw [heq, sq]), hsq] at h1
        have hr : (3 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ p - 1)
        linarith
    · by_cases hpk : p ∣ k
      · obtain ⟨c, hc⟩ := hpk
        have hc2 : 2 ≤ c := by
          rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with rfl | rfl | h
          · simp at hc; omega
          · rw [mul_one] at hc; exact absurd hc heq
          · exact h
        rcases eq_or_lt_of_le hc2 with rfl | hc3
        · have hkp_eq : k * p = (2 * p) * p := by rw [hc]; ring
          have hgcd_p : Nat.gcd p (k * p) = p := Nat.gcd_eq_left (dvd_mul_left p k)
          have hgcd_2p : Nat.gcd (2 * p) (k * p) = 2 * p :=
            Nat.gcd_eq_left (hkp_eq ▸ dvd_mul_right (2 * p) p)
          have hgcd_4p : Nat.gcd (4 * p) (k * p) = 2 * p := by
            have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
            calc Nat.gcd (4 * p) (k * p) = Nat.gcd ((2 * p) * 2) ((2 * p) * p) := by
                  rw [hkp_eq]; ring_nf
              _ = (2 * p) * Nat.gcd 2 p := Nat.gcd_mul_left _ _ _
              _ = 2 * p := by rw [hcop.gcd_eq_one, mul_one]
          have h4p_lt : 4 * p < k * p := by rw [hkp_eq]; nlinarith
          have hne : @SimpleGraph.localFracMetricDim _
              (zmodZeroDivisorsFintype (k * p) (NeZero.ne _))
              (SimpleGraph.zeroDivisorGraph (ZMod (k * p))) ≠ 1 :=
            zd_ne_one_of_triangle_nat (a := p) (b := 2 * p) (c := 4 * p)
              (by rw [hgcd_p]; omega) (by rw [hgcd_p]; nlinarith) (by rw [hkp_eq]; nlinarith)
              (by rw [hgcd_2p]; omega) (by rw [hgcd_2p]; nlinarith) (by rw [hkp_eq]; nlinarith)
              (by rw [hgcd_4p]; omega) (by rw [hgcd_4p]; exact lt_trans (by omega) h4p_lt) h4p_lt
              (by omega) (by omega) (by omega)
              (by rw [hc]; exact ⟨1, by ring⟩) (by rw [hc]; exact ⟨4, by ring⟩)
              (by rw [hc]; exact ⟨2, by ring⟩)
          exact hne h1
        · have hkp_eq : k * p = (c * p) * p := by rw [hc]; ring
          have hgcd_p : Nat.gcd p (k * p) = p := Nat.gcd_eq_left (dvd_mul_left p k)
          have hgcd_cp : Nat.gcd (c * p) (k * p) = c * p :=
            Nat.gcd_eq_left (hkp_eq ▸ dvd_mul_right (c * p) p)
          have hgcd_2cp : Nat.gcd (2 * c * p) (k * p) = c * p := by
            have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
            calc Nat.gcd (2 * c * p) (k * p) = Nat.gcd ((c * p) * 2) ((c * p) * p) := by
                  rw [hkp_eq]; ring_nf
              _ = (c * p) * Nat.gcd 2 p := Nat.gcd_mul_left _ _ _
              _ = c * p := by rw [hcop.gcd_eq_one, mul_one]
          have h2cp_lt : 2 * c * p < k * p := by
            rw [hkp_eq]
            exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hp.pos
          have hne : @SimpleGraph.localFracMetricDim _
              (zmodZeroDivisorsFintype (k * p) (NeZero.ne _))
              (SimpleGraph.zeroDivisorGraph (ZMod (k * p))) ≠ 1 :=
            zd_ne_one_of_triangle_nat (a := p) (b := c * p) (c := 2 * c * p)
              (by rw [hgcd_p]; omega) (by rw [hgcd_p]; nlinarith) (by rw [hkp_eq]; nlinarith)
              (by rw [hgcd_cp]; nlinarith) (by rw [hgcd_cp]; nlinarith) (by rw [hkp_eq]; nlinarith)
              (by rw [hgcd_2cp]; nlinarith)
              (by rw [hgcd_2cp]; exact lt_trans (by nlinarith) h2cp_lt)
              h2cp_lt (by nlinarith) (by nlinarith) (by nlinarith)
              (by rw [hc]; exact ⟨1, by ring⟩) (by rw [hc]; exact ⟨2 * c, by ring⟩)
              (by rw [hc]; exact ⟨2, by ring⟩)
          exact hne h1
      · have hnotp_k : ¬ k.Prime := fun hk_pr ↦ hkp_not hk_pr heq
        let q := k.minFac
        let a := k / q
        have hq_pr : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ k := Nat.minFac_dvd k
        have hqa : q * a = k := Nat.mul_div_cancel' hq_dvd
        have hq2 : 2 ≤ q := hq_pr.two_le
        have hq_lt : q < k := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hnotp_k (h ▸ hq_pr)
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have ha_le : a ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
          have hle : k ≤ q := by
            rw [← hqa]; exact (Nat.mul_le_mul_left q ha_le).trans_eq (mul_one q)
          exact hq_lt.not_ge hle
        have ha_lt : a < k := by
          calc a < 2 * a := by omega
            _ ≤ q * a := Nat.mul_le_mul_right a hq2
            _ = k := hqa
        by_cases hqa_ne : q ≠ a
        · have hk_qp : k ≠ q * p := fun h ↦ hpk ⟨q, by rw [h]; ring⟩
          have hk_ap : k ≠ a * p := fun h ↦ hpk ⟨a, by rw [h]; ring⟩
          have hgcd_k : Nat.gcd k (k * p) = k := Nat.gcd_eq_left ⟨p, rfl⟩
          have hgcd_qp : Nat.gcd (q * p) (k * p) = q * p :=
            Nat.gcd_eq_left (mul_dvd_mul_right hq_dvd p)
          have hgcd_ap : Nat.gcd (a * p) (k * p) = a * p :=
            Nat.gcd_eq_left (mul_dvd_mul_right ⟨q, by rw [← hqa, mul_comm]⟩ p)
          have hne : @SimpleGraph.localFracMetricDim _
              (zmodZeroDivisorsFintype (k * p) (NeZero.ne _))
              (SimpleGraph.zeroDivisorGraph (ZMod (k * p))) ≠ 1 :=
            zd_ne_one_of_triangle_nat (a := k) (b := q * p) (c := a * p)
              (by rw [hgcd_k]; omega)
              (by rw [hgcd_k]; exact lt_mul_of_one_lt_right (by omega) hp.one_lt)
              (lt_mul_of_one_lt_right (by omega) hp.one_lt)
              (by rw [hgcd_qp]; nlinarith)
              (by rw [hgcd_qp]; exact Nat.mul_lt_mul_of_pos_right hq_lt hp.pos)
              (Nat.mul_lt_mul_of_pos_right hq_lt hp.pos)
              (by rw [hgcd_ap]; nlinarith)
              (by rw [hgcd_ap]; exact Nat.mul_lt_mul_of_pos_right ha_lt hp.pos)
              (Nat.mul_lt_mul_of_pos_right ha_lt hp.pos)
              hk_qp (fun h ↦ hqa_ne (by nlinarith)) hk_ap
              ⟨q, by rw [← hqa]; ring⟩ ⟨p, by rw [← hqa]; ring⟩ ⟨a, by rw [← hqa]; ring⟩
          exact hne h1
        · rw [not_ne_iff] at hqa_ne
          have hk_qq : k = q * q := by rw [← hqa, hqa_ne]
          have hq3 : 3 ≤ q := by
            by_contra hlt
            have hq2' : q = 2 := by omega
            exact hk4 (by rw [hk_qq, hq2'])
          have hk_qp : k ≠ q * p := fun h ↦ hpk ⟨q, by rw [h]; ring⟩
          have hk_2qp : k ≠ 2 * q * p := fun h ↦ hpk ⟨2 * q, by rw [h]; ring⟩
          have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_pr).mpr (by omega)
          have hgcd_k : Nat.gcd k (k * p) = k := Nat.gcd_eq_left ⟨p, rfl⟩
          have hgcd_qp : Nat.gcd (q * p) (k * p) = q * p :=
            Nat.gcd_eq_left (mul_dvd_mul_right hq_dvd p)
          have hgcd_2qp : Nat.gcd (2 * q * p) (k * p) = q * p := by
            calc Nat.gcd (2 * q * p) (k * p) = Nat.gcd ((q * p) * 2) ((q * p) * q) := by
                  rw [hk_qq]; ring_nf
              _ = (q * p) * Nat.gcd 2 q := Nat.gcd_mul_left _ _ _
              _ = q * p := by rw [hcop2q.gcd_eq_one, mul_one]
          have h2qp_lt : 2 * q * p < k * p := by
            rw [hk_qq]
            exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hp.pos
          have hne : @SimpleGraph.localFracMetricDim _
              (zmodZeroDivisorsFintype (k * p) (NeZero.ne _))
              (SimpleGraph.zeroDivisorGraph (ZMod (k * p))) ≠ 1 :=
            zd_ne_one_of_triangle_nat (a := k) (b := q * p) (c := 2 * q * p)
              (by rw [hgcd_k]; omega)
              (by rw [hgcd_k]; exact lt_mul_of_one_lt_right (by omega) hp.one_lt)
              (lt_mul_of_one_lt_right (by omega) hp.one_lt)
              (by rw [hgcd_qp]; nlinarith)
              (by rw [hgcd_qp]; exact Nat.mul_lt_mul_of_pos_right hq_lt hp.pos)
              (Nat.mul_lt_mul_of_pos_right hq_lt hp.pos)
              (by rw [hgcd_2qp]; nlinarith)
              (by rw [hgcd_2qp]; exact Nat.mul_lt_mul_of_pos_right hq_lt hp.pos)
              h2qp_lt hk_qp (by nlinarith) hk_2qp
              ⟨q, by rw [hk_qq]; ring⟩ ⟨2 * p, by rw [hk_qq]; ring⟩ ⟨2 * q, by rw [hk_qq]; ring⟩
          exact hne h1
  · rintro (⟨hk_pr, hkp⟩ | rfl | ⟨rfl, rfl⟩)
    · exact zeroDivisorGraph_zmod_mul_primes_localFracMetricDim hk_pr hp hkp
    · exact theorem7_zeroDivisor_four_mul_prime hp hp3
    · rw [localFracMetricDim_zmod_congr (by decide) (by decide) (by decide : 3 * 3 = 9)]
      exact theorem7_zeroDivisor_nine

end TheoremSevenIff

/-! ### 2. General prime-power exact formulas `G(ℤ_{p^k})` (`p ≥ 3`, `k ≥ 2`) -/

section TheoremSevenPrimePow

private lemma zd_vp_pos {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (x : Ring.nonZeroZeroDivisors (ZMod (p ^ k))) :
    1 ≤ x.1.val.factorization p := by
  have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
  obtain ⟨hdvd, hd1, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hr_pos : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    omega
  have hpd : p ∣ x.1.val :=
    dvd_trans (dvd_pow_self p (by omega)) (hr ▸ Nat.gcd_dvd_left x.1.val (p ^ k))
  exact (hp.dvd_iff_one_le_factorization hx0).mp hpd

private lemma zd_vp_lt {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (x : Ring.nonZeroZeroDivisors (ZMod (p ^ k))) :
    x.1.val.factorization p < k := by
  by_contra hge
  have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
  have hdvd : p ^ k ∣ x.1.val := (hp.pow_dvd_iff_le_factorization hx0).mpr (by omega)
  exact (ZMod.val_lt x.1).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hdvd)

private lemma zd_gcd_pow {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (x : Ring.nonZeroZeroDivisors (ZMod (p ^ k))) :
    Nat.gcd x.1.val (p ^ k) = p ^ x.1.val.factorization p := by
  have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
  obtain ⟨hdvd, _, _⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hle : r ≤ x.1.val.factorization p :=
    (hp.pow_dvd_iff_le_factorization hx0).mp (hr ▸ Nat.gcd_dvd_left _ _)
  have hge : x.1.val.factorization p ≤ r := by
    by_contra hlt
    have h1 : r + 1 ≤ x.1.val.factorization p := by omega
    have h2 : r + 1 ≤ k := Nat.le_trans h1 (Nat.le_of_lt (zd_vp_lt hp x))
    have hd1 : p ^ (r + 1) ∣ x.1.val := (hp.pow_dvd_iff_le_factorization hx0).mpr h1
    have hd2 : p ^ (r + 1) ∣ p ^ k := Nat.pow_dvd_pow p h2
    have hdg : p ^ (r + 1) ∣ Nat.gcd x.1.val (p ^ k) := Nat.dvd_gcd hd1 hd2
    rw [hr] at hdg
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)).not_ge
      (Nat.le_of_dvd (pow_pos hp.pos r) hdg)
  rw [hr, Nat.le_antisymm hge hle]

private def zd_pow_elem {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) :=
  ⟨((p ^ a : ℕ) : ZMod (p ^ k)), ZMod.natCast_mem_nonZeroZeroDivisors
    (Nat.pow_dvd_pow p hak.le)
    (lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos ha1))
    (Nat.pow_lt_pow_right hp.one_lt hak)⟩

private lemma zd_pow_elem_val {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) :
    (zd_pow_elem hp a ha1 hak).1.val = p ^ a :=
  ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt hak)

private lemma zd_pow_elem_vp {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    (a : ℕ) (ha1 : 1 ≤ a) (hak : a < k) :
    (zd_pow_elem hp a ha1 hak).1.val.factorization p = a := by
  rw [zd_pow_elem_val, hp.factorization_pow, Finsupp.single_eq_same]

private lemma zd_card_filter_vp_ge {p k r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hrk : r < k)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ k)))] :
    (Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
      r ≤ x.1.val.factorization p).card = p ^ (k - r) - 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let K := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
    r ≤ x.1.val.factorization p
  have hmem_K : ∀ x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)), x ∈ K ↔ p ^ r ∣ x.1.val := by
    intro x
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hp.pow_dvd_iff_le_factorization hx0).symm
  have hpow_eq : p ^ k = p ^ r * p ^ (k - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hrk.le]
  have h1_lt_pr : 1 < p ^ r :=
    lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos hr1)
  have h1_le_pkr : 1 ≤ p ^ (k - r) := Nat.one_le_pow _ _ hp.pos
  let eK : Fin (p ^ (k - r) - 1) ≃ K :=
    { toFun := fun i ↦ ⟨⟨((p ^ r * (i.val + 1) : ℕ) : ZMod (p ^ k)), by
        have hi_lt : i.val + 1 < p ^ (k - r) := by omega
        have hlt : p ^ r * (i.val + 1) < p ^ k := by
          rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left hi_lt (by positivity)
        have hgcd : Nat.gcd (p ^ r * (i.val + 1)) (p ^ k) =
            p ^ r * Nat.gcd (i.val + 1) (p ^ (k - r)) := by
          rw [hpow_eq, Nat.gcd_mul_left]
        have hg_pos : 1 ≤ Nat.gcd (i.val + 1) (p ^ (k - r)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        have hg_lt : Nat.gcd (i.val + 1) (p ^ (k - r)) < p ^ (k - r) :=
          lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) hi_lt
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, hgcd]
        exact ⟨lt_of_lt_of_le h1_lt_pr (Nat.le_mul_of_pos_right _ hg_pos),
          by rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left hg_lt (by positivity)⟩⟩, by
        have hi_lt : i.val + 1 < p ^ (k - r) := by omega
        have hlt : p ^ r * (i.val + 1) < p ^ k := by
          rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left hi_lt (by positivity)
        rw [hmem_K]
        change p ^ r ∣ ((p ^ r * (i.val + 1) : ℕ) : ZMod (p ^ k)).val
        rw [ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right _ _⟩
      invFun := fun x ↦ ⟨x.1.1.val / p ^ r - 1, by
        have hpr_dvd : p ^ r ∣ x.1.1.val := (hmem_K x.1).mp x.2
        have hx0 : 0 < x.1.1.val := Nat.pos_of_ne_zero fun h ↦ x.1.2.1 ((ZMod.val_eq_zero _).mp h)
        have h1 : 1 ≤ x.1.1.val / p ^ r := Nat.div_pos (Nat.le_of_dvd hx0 hpr_dvd) (by positivity)
        have h2 : x.1.1.val / p ^ r < p ^ (k - r) :=
          Nat.div_lt_of_lt_mul (hpow_eq ▸ ZMod.val_lt x.1.1)
        omega⟩
      left_inv := fun i ↦ by
        ext1
        have hi_lt : i.val + 1 < p ^ (k - r) := by omega
        have hlt : p ^ r * (i.val + 1) < p ^ k := by
          rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left hi_lt (by positivity)
        change ((p ^ r * (i.val + 1) : ℕ) : ZMod (p ^ k)).val / p ^ r - 1 = i.val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by positivity)]
        omega
      right_inv := fun x ↦ by
        ext1; ext1
        have hpr_dvd : p ^ r ∣ x.1.1.val := (hmem_K x.1).mp x.2
        have hx0 : 0 < x.1.1.val := Nat.pos_of_ne_zero fun h ↦ x.1.2.1 ((ZMod.val_eq_zero _).mp h)
        have h1 : 1 ≤ x.1.1.val / p ^ r := Nat.div_pos (Nat.le_of_dvd hx0 hpr_dvd) (by positivity)
        change ((p ^ r * (x.1.1.val / p ^ r - 1 + 1) : ℕ) : ZMod (p ^ k)) = x.1.1
        rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel' hpr_dvd, ZMod.natCast_zmod_val] }
  simpa using (Fintype.card_congr eK.symm).trans (Fintype.card_fin (p ^ (k - r) - 1))

private lemma zd_two_le_card_stratum {p k a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha1 : 1 ≤ a) (hak : a < k)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ k)))] :
    2 ≤ (Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
      x.1.val.factorization p = a).card := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let S := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
    x.1.val.factorization p = a
  let e : ↥S ≃ ZMod.zeroDivisorStratum (p ^ k) (p ^ a) :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.mem_zeroDivisorStratum_iff, zd_gcd_pow hp x]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.pow_right_injective hp.two_le h⟩
  have hdvd : p ^ a ∣ p ^ k := Nat.pow_dvd_pow p hak.le
  have h1lt : 1 < p ^ a :=
    lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos ha1)
  have hlt : p ^ a < p ^ k := Nat.pow_lt_pow_right hp.one_lt hak
  have hcard : S.card = (p ^ k / p ^ a).totient := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      ZMod.card_zeroDivisorStratum hdvd h1lt hlt]
  rw [hcard, Nat.pow_div hak.le hp.pos, Nat.totient_prime_pow hp (by omega)]
  have h1p : 1 ≤ p ^ (k - a - 1) := Nat.one_le_pow _ _ hp.pos
  have hp1 : 2 ≤ p - 1 := by omega
  nlinarith

private lemma zd_edist_eq_of_vp_eq {p k : ℕ} (hp : p.Prime) [NeZero (p ^ k)]
    {u v z : Ring.nonZeroZeroDivisors (ZMod (p ^ k))}
    (hvp : u.1.val.factorization p = v.1.val.factorization p)
    (hzu : z ≠ u) (hzv : z ≠ v) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).edist z u =
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).edist z v := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))
  have hswap_vp : ∀ w : Ring.nonZeroZeroDivisors (ZMod (p ^ k)),
      (Equiv.swap u v w).1.val.factorization p = w.1.val.factorization p := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp [Equiv.swap_apply_left, hvp]
    · by_cases hwv : w = v
      · subst hwv; simp [Equiv.swap_apply_right, hvp]
      · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]
  let φ : G ≃g G :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := fun {x y} ↦ by
        by_cases hxy : x = y
        · subst hxy
          exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩
        · have hne' : Equiv.swap u v x ≠ Equiv.swap u v y :=
            (Equiv.swap u v).injective.ne hxy
          change G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y
          rw [SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hne',
            SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hxy,
            hswap_vp x, hswap_vp y] }
  have h := φ.edist_eq z u
  have hφz : φ z = z := Equiv.swap_apply_of_ne_of_ne hzu hzv
  have hφu : φ u = v := Equiv.swap_apply_left u v
  rw [hφz, hφu] at h
  exact h.symm

private lemma zd_true_twin_stratum_lb {p k a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha1 : 1 ≤ a) (hak : a < k) (hka : k ≤ 2 * a)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ k)))]
    {ζ : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) → ℝ}
    (hζ : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).IsLocalResolvingFun ζ) :
    ((Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
        x.1.val.factorization p = a).card : ℝ) / 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
        x.1.val.factorization p = a), ζ x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))
  let S := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
    x.1.val.factorization p = a
  have hS2 : 2 ≤ S.card := zd_two_le_card_stratum hp hp3 ha1 hak
  have hpair : ∀ u ∈ S, ∀ v ∈ S.erase u, (1 : ℝ) ≤ ζ u + ζ v := by
    intro u hu v hv
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hu_vp : u.1.val.factorization p = a := (Finset.mem_filter.mp hu).2
    have hv_vp : v.1.val.factorization p = a :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
    have hadj : G.Adj u v :=
      (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp huv).mpr
        (by rw [hu_vp, hv_vp]; omega)
    have hR : G.localResolvingFinset s(u, v) = {u, v} := by
      ext z
      simp only [SimpleGraph.mem_localResolvingFinset_iff,
        SimpleGraph.edgeLocalResolvingNeighborhood_mk,
        SimpleGraph.mem_localResolvingNeighborhood_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        exact hne (zd_edist_eq_of_vp_eq hp (hu_vp.trans hv_vp.symm) hnot.1 hnot.2)
      · rintro (rfl | rfl)
        · exact SimpleGraph.left_mem_localResolvingNeighborhood huv
        · exact SimpleGraph.right_mem_localResolvingNeighborhood huv
    have h1 := hζ.one_le_sum ⟨s(u, v), hadj⟩
    rwa [hR, Finset.sum_pair huv] at h1
  have hsum_le : ∑ u ∈ S, ∑ _ ∈ S.erase u, (1 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, (ζ u + ζ v) :=
    Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpair u hu v hv
  have hLHS : ∑ u ∈ S, ∑ _ ∈ S.erase u, (1 : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have hinner : ∀ u ∈ S, ∑ _ ∈ S.erase u, (1 : ℝ) = (S.card : ℝ) - 1 := by
      intro u hu
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu,
        Nat.cast_sub (by omega : 1 ≤ S.card)]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hRHS : ∑ u ∈ S, ∑ v ∈ S.erase u, (ζ u + ζ v) =
      2 * ((S.card : ℝ) - 1) * ∑ u ∈ S, ζ u := by
    have h1 : ∀ u ∈ S, ∑ v ∈ S.erase u, (ζ u + ζ v) =
        ((S.card : ℝ) - 1) * ζ u + ((∑ v ∈ S, ζ v) - ζ u) := by
      intro u hu
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu,
        Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one, Finset.sum_erase_eq_sub hu]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hLHS, hRHS] at hsum_le
  have hden : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
    linarith
  change (S.card : ℝ) / 2 ≤ ∑ x ∈ S, ζ x
  nlinarith

private lemma zd_filter_ge_sum_lb {p k r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr1 : 1 ≤ r) (hkr : k ≤ 2 * r)
    [Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ k)))]
    {ζ : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) → ℝ}
    (hζ : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).IsLocalResolvingFun ζ) :
    ((Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
        r ≤ x.1.val.factorization p).card : ℝ) / 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
        r ≤ x.1.val.factorization p), ζ x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let S : ℕ → Finset (Ring.nonZeroZeroDivisors (ZMod (p ^ k))) := fun a ↦
    Finset.univ.filter fun x ↦ x.1.val.factorization p = a
  let K := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦
    r ≤ x.1.val.factorization p
  have hK_eq : K = (Finset.Ico r k).biUnion S := by
    ext x
    simp only [K, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Ico]
    exact ⟨fun hr ↦ ⟨x.1.val.factorization p, ⟨hr, zd_vp_lt hp x⟩, rfl⟩,
      fun ⟨_, ⟨hr, _⟩, ha⟩ ↦ ha ▸ hr⟩
  have hdisj : (Finset.Ico r k : Set ℕ).PairwiseDisjoint S := fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)
  change (K.card : ℝ) / 2 ≤ ∑ x ∈ K, ζ x
  rw [hK_eq, Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj]
  push_cast
  have hsum : ∑ a ∈ Finset.Ico r k, ((S a).card : ℝ) * (2 : ℝ)⁻¹ ≤
      ∑ a ∈ Finset.Ico r k, ∑ i ∈ S a, ζ i := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha_mem := Finset.mem_Ico.mp ha
    simpa [div_eq_mul_inv] using
      zd_true_twin_stratum_lb hp hp3 (Nat.le_trans hr1 ha_mem.1) ha_mem.2 (by omega) hζ
  rw [← Finset.sum_mul, ← div_eq_mul_inv] at hsum
  exact hsum

private lemma zd_edist_eq_two_of_two_step {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hne : x ≠ y) (hnot : ¬ G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    G.edist x y = 2 := by
  have hle : G.edist x y ≤ 2 := by
    have htri := SimpleGraph.edist_triangle (G := G) (u := x) (v := z) (w := y)
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy] at htri
    simpa [one_add_one_eq_two] using htri
  have h0 : G.edist x y ≠ 0 := by rwa [ne_eq, SimpleGraph.edist_eq_zero_iff]
  have h1 : G.edist x y ≠ 1 := by rwa [ne_eq, SimpleGraph.edist_eq_one_iff_adj]
  have hnt : G.edist x y ≠ ⊤ := fun ht ↦ by rw [ht] at hle; simp at hle
  lift G.edist x y to ℕ using hnt with d
  norm_cast at hle h0 h1 ⊢
  omega

/-- **Theorem 7, `n = p ^ (2 * m)` even-exponent case** (`\label{mt:02}`, `line 1450`, Table 1):
for any odd prime `p ≥ 3` and `1 ≤ m`,
`(SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).localFracMetricDim = (p ^ m - 1) / 2`. -/
theorem theorem7_zeroDivisor_prime_pow_even {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p ^ (2 * m)) (pow_ne_zero (2 * m) hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))) = ((p ^ m - 1 : ℕ) : ℝ) / 2 := by
  classical
  have : NeZero (p ^ (2 * m)) := ⟨pow_ne_zero (2 * m) hp.ne_zero⟩
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m)))) :=
    zmodZeroDivisorsFintype (p ^ (2 * m)) (pow_ne_zero (2 * m) hp.ne_zero)
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))
  let K := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))) ↦
    m ≤ x.1.val.factorization p
  have hK_card : K.card = p ^ m - 1 := by
    have h := zd_card_filter_vp_ge (k := 2 * m) hp hm (by omega)
    rw [show 2 * m - m = m by omega] at h
    exact h
  let u₀ := zd_pow_elem (k := 2 * m) hp m hm (by omega)
  have hu₀_vp : u₀.1.val.factorization p = m := zd_pow_elem_vp (k := 2 * m) hp m hm (by omega)
  let ζ : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))) → ℝ :=
    fun x ↦ if x ∈ K then (1 : ℝ) / 2 else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ by dsimp [ζ]; split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
    have hadj_vp := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp huv.ne).mp huv
    have hpair : ∀ a b : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))), a ≠ b →
        a ∈ G.localResolvingFinset s(u, v) → b ∈ G.localResolvingFinset s(u, v) →
        a ∈ K → b ∈ K → (1 : ℝ) ≤ ∑ x ∈ G.localResolvingFinset s(u, v), ζ x := by
      intro a b hab haR hbR haK hbK
      have hsub : ({a, b} : Finset _) ⊆ G.localResolvingFinset s(u, v) := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h1 : (1 : ℝ) ≤ ∑ x ∈ ({a, b} : Finset _), ζ x := by
        rw [Finset.sum_pair hab]; dsimp [ζ]; simp [haK, hbK]; norm_num
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
        dsimp [ζ]; split_ifs <;> norm_num)
    have hmemU : u ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
      exact SimpleGraph.left_mem_localResolvingNeighborhood huv.ne
    have hmemV : v ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
      exact SimpleGraph.right_mem_localResolvingNeighborhood huv.ne
    have hu₀K : u₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
    · exact hpair u v huv.ne hmemU hmemV huK hvK
    · have hu_vp : m + 1 ≤ u.1.val.factorization p := by
        have hv_lt : v.1.val.factorization p < m := by
          by_contra hge; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        omega
      have hu₀u : u₀ ≠ u := fun h ↦ by
        have hvp := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))) ↦
          z.1.val.factorization p) h
        rw [hu₀_vp] at hvp; omega
      have hadj_u₀u : G.Adj u₀ u :=
        (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hu₀u).mpr (by omega)
      have hnot_u₀v : ¬ G.Adj u₀ v := fun h ↦ by
        have hv_lt : v.1.val.factorization p < m := by
          by_contra hge; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hle := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp h.ne).mp h
        omega
      have hu₀R : u₀ ∈ G.localResolvingFinset s(u, v) := by
        rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj_u₀u]
        exact fun h ↦ hnot_u₀v (SimpleGraph.edist_eq_one_iff_adj.mp h.symm)
      exact hpair u₀ u hu₀u hu₀R hmemU hu₀K huK
    · have hv_vp : m + 1 ≤ v.1.val.factorization p := by
        have hu_lt : u.1.val.factorization p < m := by
          by_contra hge; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        omega
      have hu₀v : u₀ ≠ v := fun h ↦ by
        have hvp := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))) ↦
          z.1.val.factorization p) h
        rw [hu₀_vp] at hvp; omega
      have hadj_u₀v : G.Adj u₀ v :=
        (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hu₀v).mpr (by omega)
      have hnot_u₀u : ¬ G.Adj u₀ u := fun h ↦ by
        have hu_lt : u.1.val.factorization p < m := by
          by_contra hge; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hle := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp h.ne).mp h
        omega
      have hu₀R : u₀ ∈ G.localResolvingFinset s(u, v) := by
        rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj_u₀v]
        exact fun h ↦ hnot_u₀u (SimpleGraph.edist_eq_one_iff_adj.mp h)
      exact hpair u₀ v hu₀v hu₀R hmemV hu₀K hvK
    · have hu_lt : u.1.val.factorization p < m := by
        by_contra hge; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hv_lt : v.1.val.factorization p < m := by
        by_contra hge; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      omega
  have hub : G.localFracMetricDim ≤ ((p ^ m - 1 : ℕ) : ℝ) / 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hsum : ∑ x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))), ζ x =
        ((p ^ m - 1 : ℕ) : ℝ) / 2 := by
      dsimp [ζ]
      rw [← Finset.sum_filter, show Finset.univ.filter (fun x ↦ x ∈ K) = K by ext x; simp,
        Finset.sum_const, hK_card, nsmul_eq_mul]
      ring
    linarith
  have hlb : ((p ^ m - 1 : ℕ) : ℝ) / 2 ≤ G.localFracMetricDim := by
    refine G.le_localFracMetricDim_of_forall fun η hη ↦ ?_
    have hK_lb := zd_filter_ge_sum_lb (k := 2 * m) hp hp3 hm (by omega) hη
    have hall := Finset.sum_le_univ_sum_of_nonneg (s := K) hη.nonneg
    rw [hK_card] at hK_lb
    linarith
  exact le_antisymm hub hlb

/-- **Theorem 7, `n = p ^ (2 * m + 1)` odd-exponent case** (`\label{mt:02}`, `line 1450`, Table 1):
for any odd prime `p ≥ 3` and `1 ≤ m`,
`(SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m + 1)))).localFracMetricDim = p ^ m / 2`. -/
theorem theorem7_zeroDivisor_prime_pow_odd {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p ^ (2 * m + 1)) (pow_ne_zero (2 * m + 1) hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m + 1)))) = ((p ^ m : ℕ) : ℝ) / 2 := by
  classical
  have : NeZero (p ^ (2 * m + 1)) := ⟨pow_ne_zero (2 * m + 1) hp.ne_zero⟩
  let : Fintype (Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1)))) :=
    zmodZeroDivisorsFintype (p ^ (2 * m + 1)) (pow_ne_zero (2 * m + 1) hp.ne_zero)
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m + 1)))
  let K := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
    m + 1 ≤ x.1.val.factorization p
  have hK_card : K.card = p ^ m - 1 := by
    have h := zd_card_filter_vp_ge (k := 2 * m + 1) hp (by omega : 1 ≤ m + 1) (by omega)
    rw [show 2 * m + 1 - (m + 1) = m by omega] at h
    exact h
  let u₀ := zd_pow_elem (k := 2 * m + 1) hp m hm (by omega)
  have hu₀_vp : u₀.1.val.factorization p = m := zd_pow_elem_vp (k := 2 * m + 1) hp m hm (by omega)
  have hu₀_notK : u₀ ∉ K := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, hu₀_vp]; omega
  let ζ : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) → ℝ :=
    fun x ↦ if x ∈ K ∨ x = u₀ then (1 : ℝ) / 2 else 0
  have hζ : G.IsLocalResolvingFun ζ := by
    rw [SimpleGraph.isLocalResolvingFun_iff]
    refine ⟨fun x ↦ by dsimp [ζ]; split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
    have hadj_vp := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp huv.ne).mp huv
    have hpair : ∀ a b : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))), a ≠ b →
        a ∈ G.localResolvingFinset s(u, v) → b ∈ G.localResolvingFinset s(u, v) →
        (a ∈ K ∨ a = u₀) → (b ∈ K ∨ b = u₀) →
        (1 : ℝ) ≤ ∑ x ∈ G.localResolvingFinset s(u, v), ζ x := by
      intro a b hab haR hbR haK hbK
      have hsub : ({a, b} : Finset _) ⊆ G.localResolvingFinset s(u, v) := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h1 : (1 : ℝ) ≤ ∑ x ∈ ({a, b} : Finset _), ζ x := by
        rw [Finset.sum_pair hab]; dsimp [ζ]; simp [haK, hbK]; norm_num
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
        dsimp [ζ]; split_ifs <;> norm_num)
    have hmemU : u ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
      exact SimpleGraph.left_mem_localResolvingNeighborhood huv.ne
    have hmemV : v ∈ G.localResolvingFinset s(u, v) := by
      rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
      exact SimpleGraph.right_mem_localResolvingNeighborhood huv.ne
    by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
    · exact hpair u v huv.ne hmemU hmemV (Or.inl huK) (Or.inl hvK)
    · have hu_vp : m + 1 ≤ u.1.val.factorization p := (Finset.mem_filter.mp huK).2
      have hv_le : v.1.val.factorization p ≤ m := by
        by_contra hge; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hu₀u : u₀ ≠ u := fun h ↦ hu₀_notK (h ▸ huK)
      have hadj_u₀u : G.Adj u₀ u :=
        (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hu₀u).mpr (by omega)
      have hnot_u₀v : ¬ G.Adj u₀ v := fun h ↦ by
        have hle := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp h.ne).mp h
        omega
      have hu₀R : u₀ ∈ G.localResolvingFinset s(u, v) := by
        rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj_u₀u]
        exact fun h ↦ hnot_u₀v (SimpleGraph.edist_eq_one_iff_adj.mp h.symm)
      exact hpair u₀ u hu₀u hu₀R hmemU (Or.inr rfl) (Or.inl huK)
    · have hv_vp : m + 1 ≤ v.1.val.factorization p := (Finset.mem_filter.mp hvK).2
      have hu_le : u.1.val.factorization p ≤ m := by
        by_contra hge; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hu₀v : u₀ ≠ v := fun h ↦ hu₀_notK (h ▸ hvK)
      have hadj_u₀v : G.Adj u₀ v :=
        (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hu₀v).mpr (by omega)
      have hnot_u₀u : ¬ G.Adj u₀ u := fun h ↦ by
        have hle := (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp h.ne).mp h
        omega
      have hu₀R : u₀ ∈ G.localResolvingFinset s(u, v) := by
        rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj_u₀v]
        exact fun h ↦ hnot_u₀u (SimpleGraph.edist_eq_one_iff_adj.mp h)
      exact hpair u₀ v hu₀v hu₀R hmemV (Or.inr rfl) (Or.inl hvK)
    · have hu_le : u.1.val.factorization p ≤ m := by
        by_contra hge; exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hv_le : v.1.val.factorization p ≤ m := by
        by_contra hge; exact hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      omega
  have hub : G.localFracMetricDim ≤ ((p ^ m : ℕ) : ℝ) / 2 := by
    have hle := G.localFracMetricDim_le_of_isLocalResolvingFun hζ
    have hfilt : (Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
        x ∈ K ∨ x = u₀) = insert u₀ K := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      tauto
    have h1pm : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    have hsum : ∑ x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))), ζ x =
        ((p ^ m : ℕ) : ℝ) / 2 := by
      dsimp [ζ]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_insert_of_notMem hu₀_notK,
        hK_card, Nat.sub_add_cancel h1pm, nsmul_eq_mul]
      ring
    linarith
  have hlb : ((p ^ m : ℕ) : ℝ) / 2 ≤ G.localFracMetricDim := by
    refine G.le_localFracMetricDim_of_forall fun η hη ↦ ?_
    let Sm := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
      x.1.val.factorization p = m
    let Sm1 := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
      x.1.val.factorization p = m + 1
    let Khigh := Finset.univ.filter fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
      m + 2 ≤ x.1.val.factorization p
    have hd_m_m1 : Disjoint Sm Sm1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd_m_hi : Disjoint Sm Khigh := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd_m1_hi : Disjoint Sm1 Khigh := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd_part : Disjoint Sm (Sm1 ∪ Khigh) := Finset.disjoint_union_right.mpr ⟨hd_m_m1, hd_m_hi⟩
    have hK_split : K = Sm1 ∪ Khigh := by
      ext x
      simp only [K, Sm1, Khigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_split : Sm1.card + Khigh.card = p ^ m - 1 := by
      rw [← Finset.card_union_of_disjoint hd_m1_hi, ← hK_split, hK_card]
    have hSm1_card2 : 2 ≤ Sm1.card :=
      zd_two_le_card_stratum (k := 2 * m + 1) hp hp3 (by omega) (by omega)
    have hKhigh_lb := zd_filter_ge_sum_lb (k := 2 * m + 1) hp hp3 (r := m + 2)
      (by omega) (by omega) hη
    have hsum_split : ∑ x ∈ Sm, η x + ∑ x ∈ Sm1, η x + ∑ x ∈ Khigh, η x ≤
        ∑ x : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))), η x := by
      rw [add_assoc, ← Finset.sum_union hd_m1_hi, ← Finset.sum_union hd_part]
      exact Finset.sum_le_univ_sum_of_nonneg hη.nonneg
    have h1pm : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    have hcast_tot : ((Sm1.card : ℝ) + (Khigh.card : ℝ) + 1) / 2 = ((p ^ m : ℕ) : ℝ) / 2 := by
      have hn : Sm1.card + Khigh.card + 1 = p ^ m := by omega
      have hr : (Sm1.card : ℝ) + (Khigh.card : ℝ) + 1 = ((p ^ m : ℕ) : ℝ) := by exact_mod_cast hn
      rw [hr]
    by_cases hA : (1 : ℝ) / 2 ≤ ∑ x ∈ Sm, η x
    · have hSm1_lb := zd_true_twin_stratum_lb (k := 2 * m + 1) hp hp3 (a := m + 1)
        (by omega) (by omega) (by omega) hη
      linarith
    · push Not at hA
      have hw_lb : ∀ w ∈ Sm1, 1 - ∑ x ∈ Sm, η x ≤ η w := by
        intro w hw
        have hw_vp : w.1.val.factorization p = m + 1 := (Finset.mem_filter.mp hw).2
        have hu₀w : u₀ ≠ w := fun h ↦ by
          have hvp := congrArg (fun z : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
            z.1.val.factorization p) h
          rw [hu₀_vp, hw_vp] at hvp; omega
        have hadj_u₀w : G.Adj u₀ w :=
          (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hu₀w).mpr
            (by rw [hu₀_vp, hw_vp]; omega)
        have hR_sub : G.localResolvingFinset s(u₀, w) ⊆ insert w Sm := by
          intro z hz
          rw [SimpleGraph.mem_localResolvingFinset_iff,
            SimpleGraph.edgeLocalResolvingNeighborhood_mk,
            SimpleGraph.mem_localResolvingNeighborhood_iff] at hz
          have hz_ge : 1 ≤ z.1.val.factorization p := zd_vp_pos hp z
          have hz_lt : z.1.val.factorization p < 2 * m + 1 := zd_vp_lt hp z
          by_cases hzm2 : m + 2 ≤ z.1.val.factorization p
          · have hzu₀ : z ≠ u₀ := fun h ↦ by
              have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                q.1.val.factorization p) h
              omega
            have hzw : z ≠ w := fun h ↦ by
              have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                q.1.val.factorization p) h
              omega
            have ha1 : G.Adj z u₀ :=
              (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzu₀).mpr (by omega)
            have ha2 : G.Adj z w :=
              (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzw).mpr (by omega)
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha1,
              SimpleGraph.edist_eq_one_iff_adj.mpr ha2] at hz
            exact absurd rfl hz
          · by_cases hzm1 : z.1.val.factorization p = m + 1
            · by_cases hzw : z = w
              · exact hzw ▸ Finset.mem_insert_self w Sm
              · have hzu₀ : z ≠ u₀ := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have ha1 : G.Adj z u₀ :=
                  (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzu₀).mpr
                    (by omega)
                have ha2 : G.Adj z w :=
                  (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzw).mpr
                    (by omega)
                rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha1,
                  SimpleGraph.edist_eq_one_iff_adj.mpr ha2] at hz
                exact absurd rfl hz
            · by_cases hzm : z.1.val.factorization p = m
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzm⟩)
              · have hzm_lt : z.1.val.factorization p < m := by omega
                have hm2 : 2 ≤ m := by omega
                let z₀ := zd_pow_elem (k := 2 * m + 1) hp (2 * m) (by omega) (by omega)
                have hz₀_vp : z₀.1.val.factorization p = 2 * m :=
                  zd_pow_elem_vp (k := 2 * m + 1) hp (2 * m) (by omega) (by omega)
                have hzu₀ : z ≠ u₀ := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have hzw : z ≠ w := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have hzz₀ : z ≠ z₀ := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have hz₀u₀ : z₀ ≠ u₀ := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have hz₀w : z₀ ≠ w := fun h ↦ by
                  have := congrArg (fun q : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m + 1))) ↦
                    q.1.val.factorization p) h
                  omega
                have hn1 : ¬ G.Adj z u₀ := fun h ↦ by
                  have hle :=
                    (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzu₀).mp h
                  omega
                have hn2 : ¬ G.Adj z w := fun h ↦ by
                  have hle :=
                    (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzw).mp h
                  omega
                have hzz₀_adj : G.Adj z z₀ :=
                  (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hzz₀).mpr
                    (by omega)
                have hz₀u₀_adj : G.Adj z₀ u₀ :=
                  (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hz₀u₀).mpr
                    (by omega)
                have hz₀w_adj : G.Adj z₀ w :=
                  (SimpleGraph.zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hz₀w).mpr
                    (by omega)
                have hed1 := zd_edist_eq_two_of_two_step hzu₀ hn1 hzz₀_adj hz₀u₀_adj
                have hed2 := zd_edist_eq_two_of_two_step hzw hn2 hzz₀_adj hz₀w_adj
                exact absurd (hed1.trans hed2.symm) hz
        have hw_notSm : w ∉ Sm := by
          simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, hw_vp]; omega
        have h1 := hη.one_le_sum ⟨s(u₀, w), hadj_u₀w⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun x _ _ ↦ hη.nonneg x
        rw [Finset.sum_insert hw_notSm] at hle
        linarith
      have hSm1_sum : (Sm1.card : ℝ) * (1 - ∑ x ∈ Sm, η x) ≤ ∑ w ∈ Sm1, η w := by
        calc (Sm1.card : ℝ) * (1 - ∑ x ∈ Sm, η x)
            = ∑ _ ∈ Sm1, (1 - ∑ x ∈ Sm, η x) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ w ∈ Sm1, η w := Finset.sum_le_sum hw_lb
      have hSm1_r : (2 : ℝ) ≤ (Sm1.card : ℝ) := by exact_mod_cast hSm1_card2
      have hprod_nn : (0 : ℝ) ≤ ((Sm1.card : ℝ) - 1) * (1 / 2 - ∑ x ∈ Sm, η x) :=
        mul_nonneg (by linarith) (by linarith)
      have hcomb : ((Sm1.card : ℝ) + 1) / 2 ≤ ∑ x ∈ Sm, η x + ∑ w ∈ Sm1, η w := by
        linarith
      linarith
  exact le_antisymm hub hlb

/-- **Theorem 7, general prime-power repair** (`\label{mt:02}`, `line 1450`, Section 6 Table 1
`line 1740`): for every odd prime `p ≥ 3` and every exponent `k ≥ 2`,
`ldim_f(G(ℤ_{p^k}))` equals `(p ^ (k / 2) - 1) / 2` if `k` is even and
`p ^ ((k - 1) / 2) / 2` if `k` is odd (replacing the paper's `(p^{k-1} - 1) / 2` formula). -/
theorem theorem7_zeroDivisor_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    @SimpleGraph.localFracMetricDim _
      (zmodZeroDivisorsFintype (p ^ k) (pow_ne_zero k hp.ne_zero))
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))) =
      (if k % 2 = 0 then ((p ^ (k / 2) - 1 : ℕ) : ℝ) else ((p ^ ((k - 1) / 2) : ℕ) : ℝ)) / 2 := by
  by_cases hev : k % 2 = 0
  · set m := k / 2
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = 2 * m := by omega
    simp only [hev, ↓reduceIte]
    rw [localFracMetricDim_zmod_congr (pow_ne_zero k hp.ne_zero)
      (pow_ne_zero (2 * m) hp.ne_zero) (congrArg (p ^ ·) hk_eq)]
    exact theorem7_zeroDivisor_prime_pow_even hp hp3 hm1
  · set m := (k - 1) / 2
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = 2 * m + 1 := by omega
    simp only [hev, ↓reduceIte]
    rw [localFracMetricDim_zmod_congr (pow_ne_zero k hp.ne_zero)
      (pow_ne_zero (2 * m + 1) hp.ne_zero) (congrArg (p ^ ·) hk_eq)]
    exact theorem7_zeroDivisor_prime_pow_odd hp hp3 hm1

end TheoremSevenPrimePow

end Papers.arxiv_2311_03147
