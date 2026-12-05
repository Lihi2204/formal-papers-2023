module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.SeatConservation

/-!
# Infinite-Capacity Seat Linearization

Establishes slot-boundary balance, monotonicity,
multiplicity representations, matching-point characterizations, Lemma 3.7, and Theorem 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Matching Point Characterization and `seatDecomp` Representations -/

/-- Polarity balance at finite slot boundaries: whenever $s_k(i) = x < \infty$ with $k \ge 1$,
$m_k^\uparrow(x) = m_k^\downarrow(x)$. -/
theorem seatMult_up_eq_down_of_seatSlotPos {k i x : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (h : seatSlotPos k i η = (x : ℕ∞)) :
    seatMult k .up η x = seatMult k .down η x := by
  cases x with
  | zero => simp
  | succ y =>
    have hbal := seatMult_up_sub_down_eq_seatLoad_sub hk η (y + 1)
    rcases existsUnique_isSeat_or_isRecord η (by omega : 1 ≤ y + 1) with
      ⟨hrec, _⟩ | ⟨_, ⟨l, σ⟩, hls, _⟩
    · rw [seatLoad_eq_zero_of_isRecord hrec, seatLoad_eq_zero_of_isRecord hrec] at hbal; omega
    · dsimp only at hls
      have hgt : k < l := by
        by_contra hle
        exact Bool.false_ne_true ((isSeat_eq_false_of_seatSlotPos σ h (by omega)).symm.trans hls)
      cases σ
      · rw [seatLoad_eq_one_of_isSeat_up hls hk (by omega),
          seatLoad_eq_one_of_isSeat_up hls (by omega) (by omega)] at hbal; omega
      · rw [seatLoad_eq_zero_of_isSeat_down hls hk (by omega),
          seatLoad_eq_zero_of_isSeat_down hls (by omega) (by omega)] at hbal; omega

private lemma le_seatMult_of_le {k j x y : ℕ} {η : BBSConfig}
    (hup : j ≤ seatMult k .up η x) (hdn : j ≤ seatMult k .down η x) (hxy : x ≤ y) :
    j ≤ seatMult k .up η y ∧ j ≤ seatMult k .down η y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [seatMult_zero_seat] at hup hdn ⊢; exact ⟨hup, hdn⟩
  · induction y, hxy using Nat.le_induction with
    | base => exact ⟨hup, hdn⟩
    | succ m _ ih =>
      have hsu := seatMult_succ_sub_eq hk .up η m
      have hsd := seatMult_succ_sub_eq hk .down η m
      have hbal := seatMult_up_sub_down_eq_seatLoad_sub hk η (m + 1)
      cases hkp1_u : isSeat (k + 1) .up η (m + 1) with
      | true =>
        have hkp1_d : isSeat (k + 1) .down η (m + 1) = false := by
          cases hs : isSeat (k + 1) .down η (m + 1)
          · rfl
          · exact absurd (isSeat_unique hkp1_u hs).2 SeatPolarity.noConfusion
        rw [hkp1_d, Bool.toNat_false, Nat.cast_zero, sub_zero] at hsd
        rw [seatLoad_eq_one_of_isSeat_up hkp1_u hk (by omega),
          seatLoad_eq_one_of_isSeat_up hkp1_u (by omega) le_rfl, sub_self] at hbal
        omega
      | false =>
        rw [hkp1_u, Bool.toNat_false, Nat.cast_zero, sub_zero] at hsu
        cases hkp1_d : isSeat (k + 1) .down η (m + 1) with
        | false => rw [hkp1_d, Bool.toNat_false, Nat.cast_zero, sub_zero] at hsd; omega
        | true =>
          rw [seatLoad_eq_zero_of_isSeat_down hkp1_d hk (by omega),
            seatLoad_eq_zero_of_isSeat_down hkp1_d (by omega) le_rfl, sub_self] at hbal
          omega

/-- Monotonicity of `seatMult` along consecutive finite slot positions: if $s_k(i) = x_1$ and
$s_k(i + 1) = x_2$ with $k \ge 1$, then $m_k^\sigma(x_1) \le m_k^\sigma(x_2)$. -/
theorem seatMult_seatSlotPos_mono {k i x₁ x₂ : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (σ : SeatPolarity) (h₁ : seatSlotPos k i η = (x₁ : ℕ∞))
    (h₂ : seatSlotPos k (i + 1) η = (x₂ : ℕ∞)) :
    seatMult k σ η x₁ ≤ seatMult k σ η x₂ := by
  have hx12 : x₁ ≤ x₂ := by
    have hle := seatSlotPos_mono k (Nat.le_succ i) η
    rwa [h₁, h₂, ENat.natCast_le_natCast] at hle
  have hbal₁ := seatMult_up_eq_down_of_seatSlotPos hk h₁
  have hmono := le_seatMult_of_le (j := seatMult k .up η x₁) le_rfl (by omega) hx12
  cases σ <;> [exact hmono.1; exact hbal₁ ▸ hmono.2]

/-- Threshold characterization of matching points: a lattice site $x \ge 0$ lies at or to the right
of $\tau_k(j)$ if and only if both $m_k^\uparrow(x) \ge j$ and $m_k^\downarrow(x) \ge j$. -/
theorem matchingPoint_le_coe_iff {k j x : ℕ} {η : BBSConfig} :
    matchingPoint k j η ≤ (x : ℕ∞) ↔
      j ≤ seatMult k .up η x ∧ j ≤ seatMult k .down η x := by
  constructor
  · intro hle
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top x)).ne
    rw [← ht, ENat.natCast_le_natCast] at hle
    obtain ⟨⟨htu, htd⟩, _⟩ := sInf_image_natCast_eq_coe_iff.mp ht.symm
    exact le_seatMult_of_le htu htd hle
  · exact fun hx ↦ sInf_le ⟨x, hx, rfl⟩

private lemma matchingPoint_ne_seatSlotPos {k j i x : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (hj : 1 ≤ j) (hslot : seatSlotPos k i η = (x : ℕ∞)) :
    matchingPoint k j η ≠ (x : ℕ∞) := by
  intro htau
  obtain ⟨⟨hu, hd⟩, hmin⟩ :=
    sInf_image_natCast_eq_coe_iff.mp ((matchingPoint_eq_sInf_eq hk j η).symm.trans htau)
  cases x with
  | zero => simp only [seatMult_zero_pos] at hu; omega
  | succ y =>
    have hsu := seatMult_succ_sub_eq hk .up η y
    have hsd := seatMult_succ_sub_eq hk .down η y
    rw [isSeat_eq_false_of_seatSlotPos .up hslot le_rfl, Bool.toNat_false, Nat.cast_zero,
      zero_sub] at hsu
    rw [isSeat_eq_false_of_seatSlotPos .down hslot le_rfl, Bool.toNat_false, Nat.cast_zero,
      zero_sub] at hsd
    have hy_le : matchingPoint k j η ≤ (y : ℕ∞) :=
      matchingPoint_le_coe_iff.mpr ⟨by omega, by omega⟩
    rw [htau, ENat.natCast_le_natCast] at hy_le; omega

/-- Multiplicity-increment representation of the seat decomposition: when $k \ge 1$,
$s_k(i) = x_1$, and $s_k(i + 1) = x_2$, we have $\zeta_k(i) = m_k^\sigma(x_2) - m_k^\sigma(x_1)$
for each polarity $\sigma \in \{\uparrow, \downarrow\}$. -/
theorem seatDecomp_eq_seatMult_sub {k i x₁ x₂ : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (σ : SeatPolarity) (h₁ : seatSlotPos k i η = (x₁ : ℕ∞))
    (h₂ : seatSlotPos k (i + 1) η = (x₂ : ℕ∞)) :
    seatDecomp k η i = seatMult k σ η x₂ - seatMult k σ η x₁ := by
  have hbal₁ := seatMult_up_eq_down_of_seatSlotPos hk h₁
  have hbal₂ := seatMult_up_eq_down_of_seatSlotPos hk h₂
  set m₁ := seatMult k σ η x₁; set m₂ := seatMult k σ η x₂
  have hm₁_up : seatMult k .up η x₁ = m₁ := by cases σ <;> [rfl; exact hbal₁]
  have hm₁_dn : seatMult k .down η x₁ = m₁ := by cases σ <;> [exact hbal₁.symm; rfl]
  have hm₂_up : seatMult k .up η x₂ = m₂ := by cases σ <;> [rfl; exact hbal₂]
  have hm₂_dn : seatMult k .down η x₂ = m₂ := by cases σ <;> [exact hbal₂.symm; rfl]
  have hset :
      {j : ℕ | 1 ≤ j ∧ ∃ x : ℕ, matchingPoint k j η = (x : ℕ∞) ∧ effectivePos k η x = i} =
        ↑(Finset.Ioc m₁ m₂) := by
    ext j; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
    refine ⟨fun ⟨hj, x, htau, hξ⟩ ↦ ?_, fun ⟨hgt₁, hle₂⟩ ↦ ?_⟩
    · obtain ⟨hx_ge, hx_lt⟩ := effectivePos_eq_iff_seatSlotPos.mp hξ
      rw [h₁, ENat.natCast_le_natCast] at hx_ge; rw [h₂, ENat.natCast_lt_natCast] at hx_lt
      have hx_ne : x ≠ x₁ := fun hxe ↦ matchingPoint_ne_seatSlotPos hk hj h₁ (hxe ▸ htau)
      have hnot_le₁ : ¬ matchingPoint k j η ≤ (x₁ : ℕ∞) := by
        rw [htau, ENat.natCast_le_natCast]; omega
      have hle₂ : matchingPoint k j η ≤ (x₂ : ℕ∞) := by rw [htau, ENat.natCast_le_natCast]; omega
      rw [matchingPoint_le_coe_iff, hm₁_up, hm₁_dn] at hnot_le₁
      rw [matchingPoint_le_coe_iff, hm₂_up, hm₂_dn] at hle₂
      exact ⟨by omega, hle₂.1⟩
    · have hj : 1 ≤ j := by omega
      have htau_le₂ : matchingPoint k j η ≤ (x₂ : ℕ∞) := by
        rw [matchingPoint_le_coe_iff, hm₂_up, hm₂_dn]; exact ⟨hle₂, hle₂⟩
      obtain ⟨x, hx⟩ :=
        ENat.ne_top_iff_exists.mp (lt_of_le_of_lt htau_le₂ (ENat.natCast_lt_top x₂)).ne
      refine ⟨hj, x, hx.symm, ?_⟩
      rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
        ENat.natCast_lt_natCast]
      rw [← hx, ENat.natCast_le_natCast] at htau_le₂
      have hx_ne₂ : x ≠ x₂ := fun hxe ↦ matchingPoint_ne_seatSlotPos hk hj h₂ (hxe ▸ hx.symm)
      have hx_ge₁ : x₁ ≤ x := by
        by_contra hlt₁
        have hle₁ : matchingPoint k j η ≤ (x₁ : ℕ∞) := by
          rw [← hx, ENat.natCast_le_natCast]; omega
        rw [matchingPoint_le_coe_iff, hm₁_up] at hle₁; omega
      exact ⟨hx_ge₁, by omega⟩
  rw [seatDecomp_def, hset, Set.ncard_coe_finset, Nat.card_Ioc]

/-- Difference-of-cardinalities representation of the seat decomposition: when $k \ge 1$,
$s_k(i) = x_1$, and $s_k(i + 1) = x_2$, for each $\sigma \in \{\uparrow, \downarrow\}$,
$\zeta_k(i) = |\{x : \eta_k^\sigma(x) = 1, \xi_k(x) = i\}| -
|\{x : \eta_{k+1}^\sigma(x) = 1, \xi_k(x) = i + 1\}|$. -/
theorem seatDecomp_eq_card_sub_card {k i x₁ x₂ : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (σ : SeatPolarity) (h₁ : seatSlotPos k i η = (x₁ : ℕ∞))
    (h₂ : seatSlotPos k (i + 1) η = (x₂ : ℕ∞)) :
    (seatDecomp k η i : ℤ) =
      ({x : ℕ | isSeat k σ η x = true ∧ effectivePos k η x = i}.ncard : ℤ) -
        ({x : ℕ | isSeat (k + 1) σ η x = true ∧ effectivePos k η x = i + 1}.ncard : ℤ) := by
  have hx12 : x₁ < x₂ := by
    have hlt := seatSlotPos_strictMono_of_lt_top (Nat.lt_succ_self i)
      (by rw [h₂]; exact ENat.natCast_lt_top x₂)
    rwa [h₁, h₂, ENat.natCast_lt_natCast] at hlt
  have hmono := seatMult_seatSlotPos_mono hk σ h₁ h₂
  rw [seatDecomp_eq_seatMult_sub hk σ h₁ h₂, Nat.cast_sub hmono,
    seatMult_cast_eq_sum_sub hk σ η x₂, seatMult_cast_eq_sum_sub hk σ η x₁]
  have hunion : Finset.Icc 1 x₂ = Finset.Icc 1 x₁ ∪ Finset.Icc (x₁ + 1) x₂ := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 x₁) (Finset.Icc (x₁ + 1) x₂) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, Finset.sum_sub_distrib]
  have hset₁ :
      {x : ℕ | isSeat k σ η x = true ∧ effectivePos k η x = i} =
        ↑((Finset.Icc (x₁ + 1) x₂).filter (fun x ↦ isSeat k σ η x = true)) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hs, hξ⟩ ↦ ?_, fun ⟨⟨hx_ge, hx_le⟩, hs⟩ ↦ ?_⟩
    · obtain ⟨hx_ge, hx_lt⟩ := effectivePos_eq_iff_seatSlotPos.mp hξ
      rw [h₁, ENat.natCast_le_natCast] at hx_ge; rw [h₂, ENat.natCast_lt_natCast] at hx_lt
      have hx_ne₁ : x ≠ x₁ := fun hxe ↦
        Bool.false_ne_true ((isSeat_eq_false_of_seatSlotPos σ h₁ le_rfl).symm.trans (hxe ▸ hs))
      exact ⟨⟨by omega, by omega⟩, hs⟩
    · have hx_ne₂ : x ≠ x₂ := fun hxe ↦
        Bool.false_ne_true ((isSeat_eq_false_of_seatSlotPos σ h₂ le_rfl).symm.trans (hxe ▸ hs))
      refine ⟨hs, effectivePos_eq_iff_seatSlotPos.mpr ?_⟩
      rw [h₁, h₂, ENat.natCast_le_natCast, ENat.natCast_lt_natCast]; exact ⟨by omega, by omega⟩
  have hcard₁ :
      ({x : ℕ | isSeat k σ η x = true ∧ effectivePos k η x = i}.ncard : ℤ) =
        ∑ y ∈ Finset.Icc (x₁ + 1) x₂, ((isSeat k σ η y).toNat : ℤ) := by
    rw [hset₁, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by cases isSeat k σ η y <;> simp
  have hset₂ :
      {x : ℕ | isSeat (k + 1) σ η x = true ∧ effectivePos k η x = i + 1} =
        ↑((Finset.Icc (x₁ + 1) x₂).filter (fun x ↦ isSeat (k + 1) σ η x = true)) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hs, hξ⟩ ↦ ?_, fun ⟨⟨hx_ge, hx_le⟩, hs⟩ ↦ ⟨hs, ?_⟩⟩
    · have hx1 : 1 ≤ x := by cases x with | zero => simp at hs | succ _ => omega
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx1
      have hne_ξ : effectivePos k η (y + 1) ≠ effectivePos k η y := by
        rw [Ne, effectivePos_succ_eq_self_iff]; rintro ⟨l, hl, hls⟩
        rw [Finset.mem_Icc] at hl
        rcases hls with hu | hd <;> [have := (isSeat_unique hs hu).1;
          have := (isSeat_unique hs hd).1] <;> omega
      have hbd := sum_isSeat_Icc_le_one k η y
      have hstep := effectivePos_succ k η y
      have hy_lt := (effectivePos_eq_iff_seatSlotPos.mp (by omega : effectivePos k η y = i)).2
      have hx_ge := (effectivePos_eq_iff_seatSlotPos.mp hξ).1
      rw [h₂, ENat.natCast_lt_natCast] at hy_lt; rw [h₂, ENat.natCast_le_natCast] at hx_ge
      exact ⟨⟨by omega, by omega⟩, hs⟩
    · rcases eq_or_lt_of_le hx_le with rfl | hlt
      · exact effectivePos_seatSlotPos h₂
      · exfalso
        obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x)
        have hz_ξ : effectivePos k η z = i := by
          rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
            ENat.natCast_lt_natCast]; omega
        have hx_ξ : effectivePos k η (z + 1) = i := by
          rw [effectivePos_eq_iff_seatSlotPos, h₁, h₂, ENat.natCast_le_natCast,
            ENat.natCast_lt_natCast]; omega
        obtain ⟨l, hl, hls⟩ := (effectivePos_succ_eq_self_iff k η z).mp (hx_ξ.trans hz_ξ.symm)
        rw [Finset.mem_Icc] at hl
        rcases hls with hu | hd <;> [have := (isSeat_unique hs hu).1;
          have := (isSeat_unique hs hd).1] <;> omega
  have hcard₂ :
      ({x : ℕ | isSeat (k + 1) σ η x = true ∧ effectivePos k η x = i + 1}.ncard : ℤ) =
        ∑ y ∈ Finset.Icc (x₁ + 1) x₂, ((isSeat (k + 1) σ η y).toNat : ℤ) := by
    rw [hset₂, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by cases isSeat (k + 1) σ η y <;> simp
  rw [hcard₁, hcard₂]

/-! ### 5. Seat Linearization and Unconditional Finiteness on $\Omega_r$ / $\Omega_{<\infty}$ -/

/-- Exact carrier-load shift of effective positions under $T$: for all $k, x \in \mathbb{N}$,
$(T\xi)_k(x) = \xi_k(x) + W_k(x) + (TW)_k(x)$. -/
theorem effectivePos_bbsStep_top_eq_add_carrierLoad (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k (bbsStep ⊤ η) x =
      effectivePos k η x + carrierLoad (k : ℕ∞) η x + carrierLoad (k : ℕ∞) (bbsStep ⊤ η) x := by
  have hle1 := sum_seatCount_le_pos k η x
  have hle2 := sum_seatCount_le_pos k (bbsStep ⊤ η) x
  suffices hZ :
      (effectivePos k (bbsStep ⊤ η) x : ℤ) - (effectivePos k η x : ℤ) =
        (carrierLoad (k : ℕ∞) η x : ℤ) + (carrierLoad (k : ℕ∞) (bbsStep ⊤ η) x : ℤ) by omega
  rw [effectivePos_def, effectivePos_def, Nat.cast_sub hle1, Nat.cast_sub hle2,
    carrierLoad_coe_eq_sum_seatLoad, carrierLoad_coe_eq_sum_seatLoad]
  simp only [Nat.cast_sum, Nat.cast_add]
  have hdiff :
      ((x : ℤ) - ∑ l ∈ Finset.Icc 1 k,
          ((seatCount l .up (bbsStep ⊤ η) x : ℤ) + (seatCount l .down (bbsStep ⊤ η) x : ℤ))) -
        ((x : ℤ) - ∑ l ∈ Finset.Icc 1 k,
          ((seatCount l .up η x : ℤ) + (seatCount l .down η x : ℤ))) =
        ∑ l ∈ Finset.Icc 1 k,
          (((seatCount l .up η x : ℤ) + (seatCount l .down η x : ℤ)) -
            ((seatCount l .up (bbsStep ⊤ η) x : ℤ) +
              (seatCount l .down (bbsStep ⊤ η) x : ℤ))) := by
    rw [Finset.sum_sub_distrib]; omega
  rw [hdiff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hflip := seatCount_up_bbsStep_top l η x
  have h1 := seatCount_up_sub_down_eq_seatLoad l η x
  have h2 := seatCount_up_sub_down_eq_seatLoad l (bbsStep ⊤ η) x
  omega

/-- Pointwise dominance $(T\xi)_k(x) \ge \xi_k(x)$ under infinite-capacity BBS evolution. -/
theorem effectivePos_le_bbsStep_top (k : ℕ) (η : BBSConfig) (x : ℕ) :
    effectivePos k η x ≤ effectivePos k (bbsStep ⊤ η) x := by
  rw [effectivePos_bbsStep_top_eq_add_carrierLoad]; omega

/-- Slot positions never move right under $T$: $(Ts)_k(i) \le s_k(i)$ for all
$k, i \in \mathbb{N}$. -/
theorem seatSlotPos_bbsStep_top_le (k i : ℕ) (η : BBSConfig) :
    seatSlotPos k i (bbsStep ⊤ η) ≤ seatSlotPos k i η := by
  by_cases hlt : seatSlotPos k i η < ⊤
  · obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hx]
    have hge : i ≤ effectivePos k (bbsStep ⊤ η) x :=
      effectivePos_seatSlotPos hx.symm ▸ effectivePos_le_bbsStep_top k η x
    obtain ⟨y, hyx, hy_eq⟩ := effectivePos_surj_on_Iic hge
    exact le_trans (sInf_le ⟨y, hy_eq, rfl⟩) (ENat.natCast_le_natCast.mpr hyx)
  · rw [top_unique (le_of_not_gt hlt)]; exact le_top

/-- Exact shift by $k$ at drop-off seats: if site `x` is an $(l, \downarrow)$-seat of `η` with
$k \le l$, then $(T\xi)_k(x) = \xi_k(x) + k$. -/
theorem effectivePos_bbsStep_top_of_isSeat_down {k l x : ℕ} {η : BBSConfig}
    (h : isSeat l .down η x = true) (hkl : k ≤ l) :
    effectivePos k (bbsStep ⊤ η) x = effectivePos k η x + k := by
  rw [effectivePos_bbsStep_top_eq_add_carrierLoad]
  have hW0 : carrierLoad (k : ℕ∞) η x = 0 := by
    rw [carrierLoad_coe_eq_sum_seatLoad]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact seatLoad_eq_zero_of_isSeat_down h hj.1 (le_trans hj.2 hkl)
  have hup : isSeat l .up (bbsStep ⊤ η) x = true := (isSeat_up_bbsStep_top l η x).trans h
  have hTWk : carrierLoad (k : ℕ∞) (bbsStep ⊤ η) x = k := by
    rw [carrierLoad_coe_eq_sum_seatLoad]
    calc ∑ j ∈ Finset.Icc 1 k, seatLoad j (bbsStep ⊤ η) x
        = ∑ _j ∈ Finset.Icc 1 k, 1 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          exact seatLoad_eq_one_of_isSeat_up hup hj.1 (le_trans hj.2 hkl)
      _ = k := by simp
  rw [hW0, hTWk, add_zero]

/-- Preservation of nonempty finite effective-position level sets under $T$: if
$\{x : \xi_k(x) = i\}$ is nonempty and finite, then $\{x : (T\xi)_k(x) = i\}$ is also nonempty and
finite. -/
theorem nonempty_and_finite_effectivePos_bbsStep_top {k i : ℕ} {η : BBSConfig}
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    {x : ℕ | effectivePos k (bbsStep ⊤ η) x = i}.Nonempty ∧
      {x : ℕ | effectivePos k (bbsStep ⊤ η) x = i}.Finite := by
  rw [nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top] at h ⊢
  exact lt_of_le_of_lt (seatSlotPos_bbsStep_top_le k (i + 1) η) h

/-- Seat linearization theorem in $\mathbb{N}$-indexed form: if $k \ge 1$ and the level set
$\{x \in \mathbb{N} : \xi_k(x) = i\}$ is nonempty and finite, then $(T\zeta)_k(i) = \zeta_k(i - k)$
for $k \le i$ and $(T\zeta)_k(i) = 0$ for $i < k$. -/
theorem seatDecomp_bbsStep_top {k i : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    seatDecomp k (bbsStep ⊤ η) i = if k ≤ i then seatDecomp k η (i - k) else 0 := by
  have hlt_succ := nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mp h
  have hTlt_succ := lt_of_le_of_lt (seatSlotPos_bbsStep_top_le k (i + 1) η) hlt_succ
  have hTlt_i := lt_of_le_of_lt (seatSlotPos_mono k (Nat.le_succ i) (bbsStep ⊤ η)) hTlt_succ
  obtain ⟨y₁, hy₁⟩ := ENat.ne_top_iff_exists.mp hTlt_i.ne
  obtain ⟨y₂, hy₂⟩ := ENat.ne_top_iff_exists.mp hTlt_succ.ne
  have hTrep := seatDecomp_eq_card_sub_card hk .up hy₁.symm hy₂.symm
  simp only [isSeat_up_bbsStep_top] at hTrep
  split_ifs with hki
  · have hlt_ik_succ :=
      lt_of_le_of_lt (seatSlotPos_mono k (by omega : i - k + 1 ≤ i + 1) η) hlt_succ
    have hlt_ik := lt_of_le_of_lt (seatSlotPos_mono k (Nat.le_succ (i - k)) η) hlt_ik_succ
    obtain ⟨x₁, hx₁⟩ := ENat.ne_top_iff_exists.mp hlt_ik.ne
    obtain ⟨x₂, hx₂⟩ := ENat.ne_top_iff_exists.mp hlt_ik_succ.ne
    have hrep := seatDecomp_eq_card_sub_card hk .down hx₁.symm hx₂.symm
    have heq₁ : {x : ℕ | isSeat k .down η x = true ∧ effectivePos k (bbsStep ⊤ η) x = i} =
        {x : ℕ | isSeat k .down η x = true ∧ effectivePos k η x = i - k} := by
      ext x; exact and_congr_right fun hs ↦ by
        rw [effectivePos_bbsStep_top_of_isSeat_down hs le_rfl]; omega
    have heq₂ : {x : ℕ | isSeat (k + 1) .down η x = true ∧ effectivePos k (bbsStep ⊤ η) x = i + 1} =
        {x : ℕ | isSeat (k + 1) .down η x = true ∧ effectivePos k η x = i - k + 1} := by
      ext x; exact and_congr_right fun hs ↦ by
        rw [effectivePos_bbsStep_top_of_isSeat_down hs (Nat.le_succ k)]; omega
    rw [heq₁, heq₂] at hTrep; omega
  · have hempty₁ :
        {x : ℕ | isSeat k .down η x = true ∧ effectivePos k (bbsStep ⊤ η) x = i} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs hξ; rw [effectivePos_bbsStep_top_of_isSeat_down hs le_rfl] at hξ; omega
    rw [hempty₁, Set.ncard_empty, Nat.cast_zero, zero_sub] at hTrep; omega

/-- Seat linearization theorem in $\mathbb{Z}$-indexed form: under $k \ge 1$ and nonempty finiteness
of $\{x \in \mathbb{N} : \xi_k(x) = i\}$, $(T\zeta)_k(i) = \zeta_k(i - k)$. -/
theorem seatDecompInt_bbsStep_top {k i : ℕ} {η : BBSConfig} (hk : 1 ≤ k)
    (h : {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite) :
    seatDecompInt k (bbsStep ⊤ η) (i : ℤ) = seatDecompInt k η ((i : ℤ) - (k : ℤ)) := by
  rw [seatDecompInt_natCast, seatDecomp_bbsStep_top hk h, seatDecompInt_def]
  split_ifs with hki hneg <;> [omega; rw [show ((i : ℤ) - (k : ℤ)).toNat = i - k by omega]; rfl;
    omega]

/-- Every configuration $\eta \in \Omega_r$ with infinitely many records satisfies $s_k(i) < \infty$
for all $k, i \in \mathbb{N}$. -/
theorem BBSConfig.HasInfinitelyManyRecords.seatSlotPos_lt_top {η : BBSConfig}
    (h : η.HasInfinitelyManyRecords) (k i : ℕ) :
    seatSlotPos k i η < ⊤ := by
  rw [BBSConfig.hasInfinitelyManyRecords_iff] at h
  have hex_rec : ∀ m : ℕ, ∃ x : ℕ, m ≤ ∑ y ∈ Finset.Icc 1 x, (isRecord η y).toNat := by
    intro m; induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨x', ⟨hx'1, hx'_rec⟩, hlt⟩ := h.exists_gt x
      have hsub : Finset.Icc 1 x ⊆ (Finset.Icc 1 x').erase x' := fun y hy ↦ by
        rw [Finset.mem_Icc] at hy
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hy.1, by omega⟩⟩
      have hle_erase := Finset.sum_le_sum_of_subset (f := fun y ↦ (isRecord η y).toNat) hsub
      have hadd := Finset.add_sum_erase (Finset.Icc 1 x') (fun y ↦ (isRecord η y).toNat)
        (Finset.mem_Icc.mpr ⟨hx'1, le_rfl⟩)
      rw [hx'_rec, Bool.toNat_true] at hadd; exact ⟨x', by omega⟩
  obtain ⟨x, hx⟩ := hex_rec i
  have hξ : i ≤ effectivePos k η x := by rw [effectivePos_eq_sum_gt_add_record k η le_rfl]; omega
  obtain ⟨z, _, hz⟩ := effectivePos_surj_on_Iic hξ
  exact lt_of_le_of_lt (sInf_le ⟨z, hz, rfl⟩) (ENat.natCast_lt_top z)

/-- Every configuration $\eta \in \Omega_r$ with infinitely many records has nonempty finite
effective-position level sets $\{x \in \mathbb{N} : \xi_k(x) = i\}$ for all
$k, i \in \mathbb{N}$. -/
theorem BBSConfig.HasInfinitelyManyRecords.nonempty_and_finite_effectivePos {η : BBSConfig}
    (h : η.HasInfinitelyManyRecords) (k i : ℕ) :
    {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite :=
  nonempty_and_finite_effectivePos_iff_seatSlotPos_succ_lt_top.mpr (h.seatSlotPos_lt_top k (i + 1))

/-- Unconditional $\mathbb{Z}$-indexed seat linearization $(T\zeta)_k(i) = \zeta_k(i - k)$ for all
$k \ge 1$, $i \in \mathbb{Z}$, and $\eta \in \Omega_r$. -/
theorem BBSConfig.HasInfinitelyManyRecords.seatDecompInt_bbsStep_top {η : BBSConfig}
    (h : η.HasInfinitelyManyRecords) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    seatDecompInt k (Papers.arxiv_2301_00132.bbsStep ⊤ η) i = seatDecompInt k η (i - (k : ℤ)) :=
      by
  by_cases hi : i < 0
  · rw [seatDecompInt_of_neg k _ hi, seatDecompInt_of_neg k η (by omega)]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    exact Papers.arxiv_2301_00132.seatDecompInt_bbsStep_top hk
      (h.nonempty_and_finite_effectivePos k n)

/-- Every finite-ball configuration $\eta \in \Omega_{<\infty}$ satisfies $s_k(i) < \infty$ for all
$k, i \in \mathbb{N}$. -/
theorem BBSConfig.HasFiniteBalls.seatSlotPos_lt_top {η : BBSConfig} (h : η.HasFiniteBalls)
    (k i : ℕ) : seatSlotPos k i η < ⊤ :=
  h.hasInfinitelyManyRecords.seatSlotPos_lt_top k i

/-- Every finite-ball configuration $\eta \in \Omega_{<\infty}$ has nonempty finite
effective-position level sets $\{x \in \mathbb{N} : \xi_k(x) = i\}$ for all
$k, i \in \mathbb{N}$. -/
theorem BBSConfig.HasFiniteBalls.nonempty_and_finite_effectivePos {η : BBSConfig}
    (h : η.HasFiniteBalls) (k i : ℕ) :
    {x : ℕ | effectivePos k η x = i}.Nonempty ∧ {x : ℕ | effectivePos k η x = i}.Finite :=
  h.hasInfinitelyManyRecords.nonempty_and_finite_effectivePos k i

/-- Unconditional $\mathbb{Z}$-indexed seat linearization $(T\zeta)_k(i) = \zeta_k(i - k)$ for all
$k \ge 1$, $i \in \mathbb{Z}$, and $\eta \in \Omega_{<\infty}$. -/
theorem BBSConfig.HasFiniteBalls.seatDecompInt_bbsStep_top {η : BBSConfig} (h : η.HasFiniteBalls)
    {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    seatDecompInt k (Papers.arxiv_2301_00132.bbsStep ⊤ η) i = seatDecompInt k η (i - (k : ℤ)) :=
  h.hasInfinitelyManyRecords.seatDecompInt_bbsStep_top hk i

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- On the empty configuration `emptyConfig`, every site has zero $(k, \sigma)$-seats, so
`effectivePos k emptyConfig x = x` and `seatDecomp k emptyConfig i = 0` identically. -/
theorem seatDecomp_emptyConfig (k i : ℕ) : seatDecomp k emptyConfig i = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hcount : ∀ l σ x, seatCount l σ emptyConfig x = 0 := fun l σ x ↦ by
      rw [seatCount_def]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [Finset.mem_Icc] at hy
      have hrec : isRecord emptyConfig y = true :=
        isRecord_of_forall_gt_eq_false (X := 0) (fun _ _ ↦ rfl) (by omega)
      cases hs : isSeat l σ emptyConfig y with
      | false => rfl
      | true => exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec) Bool.false_ne_true
    have hξ : ∀ x, effectivePos k emptyConfig x = x := fun x ↦ by simp [effectivePos_def, hcount]
    have hslot : ∀ m, seatSlotPos k m emptyConfig = (m : ℕ∞) := fun m ↦ by
      rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]
      exact ⟨hξ m, fun y hy ↦ by simp only [Set.mem_ofPred_eq, hξ]; omega⟩
    rw [seatDecomp_eq_seatMult_sub hk .up (hslot i) (hslot (i + 1))]
    simp only [seatMult_of_pos hk, hcount, Nat.sub_zero]

/-- Active non-vacuity and linearization witness on `paperExampleConfig`: the unique $4$-soliton
sits at effective position $0$ (`seatDecomp 4 paperExampleConfig 0 = 1`) and shifts by $4$ under one
BBS step (`seatDecomp 4 (bbsStep ⊤ paperExampleConfig) 4 = 1`, while position $0$ becomes empty). -/
theorem seatDecomp_four_paperExampleConfig :
    seatDecomp 4 paperExampleConfig 0 = 1 ∧
      seatDecomp 4 (bbsStep ⊤ paperExampleConfig) 0 = 0 ∧
      seatDecomp 4 (bbsStep ⊤ paperExampleConfig) 4 = 1 := by
  have hξ18 : effectivePos 4 paperExampleConfig 18 = 0 := by decide
  have hξ19 : effectivePos 4 paperExampleConfig 19 = 1 := by decide
  have hm19 : seatMult 4 .up paperExampleConfig 19 = 1 := by decide
  have hslot1 : seatSlotPos 4 1 paperExampleConfig = ((19 : ℕ) : ℕ∞) := by
    rw [seatSlotPos_def, sInf_image_natCast_eq_coe_iff]
    refine ⟨hξ19, fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hle := effectivePos_mono_pos 4 paperExampleConfig (by omega : y ≤ 18)
    omega
  have hd0 : seatDecomp 4 paperExampleConfig 0 = 1 := by
    rw [seatDecomp_eq_seatMult_sub (by omega) .up (seatSlotPos_zero_right 4 paperExampleConfig)
      hslot1, hm19, seatMult_zero_pos]
  have hfin0 := hasFiniteBalls_paperExampleConfig.nonempty_and_finite_effectivePos 4 0
  have hfin4 := hasFiniteBalls_paperExampleConfig.nonempty_and_finite_effectivePos 4 4
  refine ⟨hd0, ?_, ?_⟩
  · rw [seatDecomp_bbsStep_top (by omega) hfin0]; simp
  · rw [seatDecomp_bbsStep_top (by omega) hfin4]; simpa using hd0

/-- Exact finite evaluation of `matchingPoint` from adjacent multiplicity bounds. -/
theorem matchingPoint_eq_coe_of_bounds {k j : ℕ} (x : ℕ) {η : BBSConfig} (hx : 1 ≤ x)
    (hge : j ≤ seatMult k .up η x ∧ j ≤ seatMult k .down η x)
    (hlt : ¬ (j ≤ seatMult k .up η (x - 1) ∧ j ≤ seatMult k .down η (x - 1))) :
    matchingPoint k j η = (x : ℕ∞) := by
  have hle : matchingPoint k j η ≤ (x : ℕ∞) := matchingPoint_le_coe_iff.mpr hge
  have hnot : ¬ matchingPoint k j η ≤ ((x - 1 : ℕ) : ℕ∞) := mt matchingPoint_le_coe_iff.mp hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top x)).ne
  rw [← hm] at hle hnot ⊢
  rw [ENat.natCast_le_natCast] at hle hnot
  exact congrArg Nat.cast (by omega : m = x)

end Papers.arxiv_2301_00132
