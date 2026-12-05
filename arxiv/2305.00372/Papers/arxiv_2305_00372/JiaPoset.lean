module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingguo Li, Hualin Miao, "The core
   compactly generated topology", arXiv:2305.00372, https://arxiv.org/abs/2305.00372v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_00372/README.md.
-/

public import Papers.arxiv_2305_00372.Section3Sober

/-!
# Section 3 (continued): Jia's Poset and Irreducible Closed Sets

Formalizes Jia's poset $P = \mathbb{N} \times \mathbb{N} \times (\mathbb{N} \cup \{\infty\})$
(lines 163–317 of Qingguo Li and Hualin Miao, *"The core compactly generated topology"*,
`arXiv:2305.00372`, including the Hasse diagram), proving that $P$ is a dcpo and characterizing
its irreducible Scott-closed subsets:

- `JiaPoset`: the poset $P = \mathbb{N} \times \mathbb{N} \times (\mathbb{N} \cup \{\infty\})$
  ordered by $(i_1, j_1, m_1) \le (i_2, j_2, m_2)$ iff either $i_1 = i_2, j_1 = j_2, m_1 \le m_2$
  or $i_2 = i_1 + 1, m_1 \le j_2, m_2 = \infty$.
- `instIsDirectedCompleteJiaPoset`: $P$ is a directed-complete partial order (dcpo).
- `hirr_jiaPoset`: $\mathbf{IRR}(\Sigma P) = \{\downarrow x \mid x \in P\} \cup \{P\}$.

## Source correspondence

- Jia's poset $P$ and Hasse diagram (`main.tex`, lines 163–317):
  `Papers.arxiv_2305_00372.JiaPoset`, `Papers.arxiv_2305_00372.instPartialOrderJiaPoset`,
  `Papers.arxiv_2305_00372.instIsDirectedCompleteJiaPoset`,
  `Papers.arxiv_2305_00372.hirr_jiaPoset`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_00372

open Topology TopologicalSpace

public section

section JiaPosetDef

/-- Jia's poset $P = \mathbb{N} \times \mathbb{N} \times (\mathbb{N} \cup \{\infty\})$. -/
@[ext]
structure JiaPoset where
  /-- First (block) index $i \in \mathbb{N}$. -/
  i : ℕ
  /-- Second (column) index $j \in \mathbb{N}$. -/
  j : ℕ
  /-- Third (height) coordinate $m \in \mathbb{N} \cup \{\infty\}$. -/
  m : WithTop ℕ

/-- The partial order relation on `JiaPoset`: $(i_1, j_1, m_1) \le (i_2, j_2, m_2)$ holds if and
only if either $i_1 = i_2, j_1 = j_2, m_1 \le m_2$ or $i_2 = i_1 + 1, m_1 \le j_2, m_2 = \infty$. -/
def jiaLe (x y : JiaPoset) : Prop :=
  (x.i = y.i ∧ x.j = y.j ∧ x.m ≤ y.m) ∨
    (y.i = x.i + 1 ∧ x.m ≤ (y.j : WithTop ℕ) ∧ y.m = ⊤)

/-- `JiaPoset` equipped with `jiaLe` is a partial order. -/
instance instPartialOrderJiaPoset : PartialOrder JiaPoset where
  le := jiaLe
  le_refl x := by exact Or.inl ⟨rfl, rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨hi₁, hj₁, hm₁⟩ | ⟨hi₁, hm₁, hm₂⟩
    · rcases hyz with ⟨hi₂, hj₂, hm₂⟩ | ⟨hi₂, hm₂, hm₃⟩
      · exact Or.inl ⟨hi₁.trans hi₂, hj₁.trans hj₂, hm₁.trans hm₂⟩
      · exact Or.inr ⟨by omega, hm₁.trans hm₂, hm₃⟩
    · rcases hyz with ⟨hi₂, hj₂, hm₂'⟩ | ⟨_, hm₂', _⟩
      · exact Or.inr ⟨by omega, hj₂ ▸ hm₁, top_le_iff.mp (hm₂ ▸ hm₂')⟩
      · exact False.elim (WithTop.not_top_le_coe z.j (hm₂ ▸ hm₂'))
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨hi₁, hj₁, hm₁⟩ | ⟨hi₁, _⟩
    · rcases hyx with ⟨_, _, hm₂⟩ | ⟨hi₂, _⟩
      · exact JiaPoset.ext hi₁ hj₁ (le_antisymm hm₁ hm₂)
      · omega
    · rcases hyx with ⟨hi₂, _⟩ | ⟨hi₂, _⟩ <;> omega

/-- Explicit characterization of the order `≤` on `JiaPoset`. -/
theorem jiaPoset_le_iff {x y : JiaPoset} :
    x ≤ y ↔ (x.i = y.i ∧ x.j = y.j ∧ x.m ≤ y.m) ∨
      (y.i = x.i + 1 ∧ x.m ≤ (y.j : WithTop ℕ) ∧ y.m = ⊤) := by
  rfl

/-- Monotonicity of the block coordinate `i` on `JiaPoset`. -/
theorem jiaPoset_i_le_of_le {x y : JiaPoset} (hxy : x ≤ y) : x.i ≤ y.i := by
  rw [jiaPoset_le_iff] at hxy
  rcases hxy with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- One-step upper bound on the block coordinate `i` for comparable elements of `JiaPoset`. -/
theorem jiaPoset_i_le_succ_of_le {x y : JiaPoset} (hxy : x ≤ y) : y.i ≤ x.i + 1 := by
  rw [jiaPoset_le_iff] at hxy
  rcases hxy with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- Every element of `JiaPoset` with height `m = ⊤` is maximal. -/
theorem jiaPoset_eq_of_top_le {x y : JiaPoset} (hx : x.m = ⊤) (hxy : x ≤ y) : y = x := by
  rw [jiaPoset_le_iff] at hxy
  rcases hxy with ⟨hi, hj, hm⟩ | ⟨_, hm, _⟩
  · exact JiaPoset.ext hi.symm hj.symm ((top_le_iff.mp (hx ▸ hm)).trans hx.symm)
  · exact False.elim (WithTop.not_top_le_coe y.j (hx ▸ hm))

/-- Every element in column `(i, j)` lies below `(i, j, ⊤)`. -/
theorem jiaPoset_le_top_in_col (i j : ℕ) (m : WithTop ℕ) :
    (⟨i, j, m⟩ : JiaPoset) ≤ ⟨i, j, ⊤⟩ := by
  rw [jiaPoset_le_iff]
  exact Or.inl ⟨rfl, rfl, le_top⟩

/-- Finite height `k ≤ j₂` in block `i` lies below `(i + 1, j₂, ⊤)`. -/
theorem jiaPoset_coe_le_next_top (i j k : ℕ) {j₂ : ℕ} (hk : k ≤ j₂) :
    (⟨i, j, (k : WithTop ℕ)⟩ : JiaPoset) ≤ ⟨i + 1, j₂, ⊤⟩ := by
  rw [jiaPoset_le_iff]
  exact Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hk, rfl⟩

/-- Every nonempty directed subset of `JiaPoset` admits a least upper bound. -/
theorem jiaPoset_directed_has_sup (D : Set JiaPoset) (hdir : DirectedOn (· ≤ ·) D)
    (hne : D.Nonempty) : ∃ u : JiaPoset, IsLUB D u := by
  classical
  by_cases hjump : ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁.i < d₂.i
  · obtain ⟨d₁, hd₁, d₂, hd₂, hlt⟩ := hjump
    obtain ⟨z, hzD, hd₁z, hd₂z⟩ := hdir d₁ hd₁ d₂ hd₂
    have hzi : z.i = d₁.i + 1 := by
      have h1 := jiaPoset_i_le_of_le hd₂z
      have h2 := jiaPoset_i_le_succ_of_le hd₁z
      omega
    have hzm : z.m = ⊤ := by
      rcases jiaPoset_le_iff.mp hd₁z with ⟨hi, _⟩ | ⟨_, _, hm⟩
      · omega
      · exact hm
    refine ⟨z, ?_, fun b hb ↦ hb hzD⟩
    intro d hd
    obtain ⟨w, _, hzw, hdw⟩ := hdir z hzD d hd
    exact (jiaPoset_eq_of_top_le hzm hzw) ▸ hdw
  · push Not at hjump
    obtain ⟨d₀, hd₀⟩ := hne
    have hall_i : ∀ d ∈ D, d.i = d₀.i := fun d hd ↦
      le_antisymm (hjump d₀ hd₀ d hd) (hjump d hd d₀ hd₀)
    have hall_j : ∀ d ∈ D, d.j = d₀.j := by
      intro d hd
      obtain ⟨z, hzD, hd₀z, hdz⟩ := hdir d₀ hd₀ d hd
      have hzi : z.i = d₀.i := hall_i z hzD
      have hj₁ : d₀.j = z.j := by
        rcases jiaPoset_le_iff.mp hd₀z with ⟨_, hj, _⟩ | ⟨hi, _⟩
        · exact hj
        · omega
      have hj₂ : d.j = z.j := by
        rcases jiaPoset_le_iff.mp hdz with ⟨_, hj, _⟩ | ⟨hi, _⟩
        · exact hj
        · have hdi := hall_i d hd; omega
      exact hj₂.trans hj₁.symm
    let M : Set (WithTop ℕ) := JiaPoset.m '' D
    let mSup : WithTop ℕ := sSup M
    have hm_lub : IsLUB M mSup := isLUB_sSup M
    refine ⟨⟨d₀.i, d₀.j, mSup⟩, ?_, ?_⟩
    · intro d hd
      rw [jiaPoset_le_iff]
      exact Or.inl ⟨hall_i d hd, hall_j d hd, hm_lub.1 (Set.mem_image_of_mem JiaPoset.m hd)⟩
    · intro b hb
      by_cases hbi : b.i = d₀.i
      · have hbj : b.j = d₀.j := by
          rcases jiaPoset_le_iff.mp (hb hd₀) with ⟨_, hj, _⟩ | ⟨hi, _⟩
          · exact hj.symm
          · omega
        have hm_le : mSup ≤ b.m := by
          refine hm_lub.2 ?_
          rintro _ ⟨d, hd, rfl⟩
          rcases jiaPoset_le_iff.mp (hb hd) with ⟨_, _, hm⟩ | ⟨hi, _⟩
          · exact hm
          · have hdi := hall_i d hd; omega
        rw [jiaPoset_le_iff]
        exact Or.inl ⟨hbi.symm, hbj.symm, hm_le⟩
      · have hd₀b := jiaPoset_le_iff.mp (hb hd₀)
        rcases hd₀b with ⟨hi, _⟩ | ⟨hi, _, hbm⟩
        · exact False.elim (hbi hi.symm)
        · have hm_le : mSup ≤ (b.j : WithTop ℕ) := by
            refine hm_lub.2 ?_
            rintro _ ⟨d, hd, rfl⟩
            rcases jiaPoset_le_iff.mp (hb hd) with ⟨hdi, _⟩ | ⟨_, hm, _⟩
            · have := hall_i d hd; omega
            · exact hm
          rw [jiaPoset_le_iff]
          exact Or.inr ⟨hi, hm_le, hbm⟩

/-- `JiaPoset` is a directed-complete partial order (dcpo). -/
instance instIsDirectedCompleteJiaPoset : Order.IsDirectedComplete JiaPoset where
  exists_isLUB D hDne hDdir := jiaPoset_directed_has_sup D hDdir hDne

/-- Dichotomy for the least upper bound `u` of a nonempty directed set `D` in `JiaPoset`: either
`u ∈ D`, or `D` lies inside the single column `(u.i, u.j)` with `u.m = ⊤` and unbounded finite
heights in `D`. -/
theorem jiaPoset_directed_isLUB_dichotomy {D : Set JiaPoset} (hdir : DirectedOn (· ≤ ·) D)
    (hne : D.Nonempty) {u : JiaPoset} (hDu : IsLUB D u) :
    u ∈ D ∨
      ((∀ d ∈ D, d.i = u.i ∧ d.j = u.j) ∧ u.m = ⊤ ∧
        ∀ M : ℕ, ∃ d ∈ D, (M : WithTop ℕ) ≤ d.m) := by
  classical
  by_cases huD : u ∈ D
  · exact Or.inl huD
  · right
    have hno_jump : ∀ d₁ ∈ D, ∀ d₂ ∈ D, ¬ d₁.i < d₂.i := by
      intro d₁ hd₁ d₂ hd₂ hlt
      obtain ⟨z, hzD, hd₁z, hd₂z⟩ := hdir d₁ hd₁ d₂ hd₂
      have hzi : z.i = d₁.i + 1 := by
        have h1 := jiaPoset_i_le_of_le hd₂z
        have h2 := jiaPoset_i_le_succ_of_le hd₁z
        omega
      have hzm : z.m = ⊤ := by
        rcases jiaPoset_le_iff.mp hd₁z with ⟨hi, _⟩ | ⟨_, _, hm⟩
        · omega
        · exact hm
      have hz_lub : IsLUB D z := by
        refine ⟨fun d hd ↦ ?_, fun b hb ↦ hb hzD⟩
        obtain ⟨w, _, hzw, hdw⟩ := hdir z hzD d hd
        exact (jiaPoset_eq_of_top_le hzm hzw) ▸ hdw
      exact huD (hDu.unique hz_lub ▸ hzD)
    obtain ⟨d₀, hd₀⟩ := hne
    have hall_i₀ : ∀ d ∈ D, d.i = d₀.i := fun d hd ↦
      le_antisymm (not_lt.mp (hno_jump d₀ hd₀ d hd)) (not_lt.mp (hno_jump d hd d₀ hd₀))
    have hall_j₀ : ∀ d ∈ D, d.j = d₀.j := by
      intro d hd
      obtain ⟨z, hzD, hd₀z, hdz⟩ := hdir d₀ hd₀ d hd
      have hzi : z.i = d₀.i := hall_i₀ z hzD
      have hj₁ : d₀.j = z.j := by
        rcases jiaPoset_le_iff.mp hd₀z with ⟨_, hj, _⟩ | ⟨hi, _⟩
        · exact hj
        · omega
      have hj₂ : d.j = z.j := by
        rcases jiaPoset_le_iff.mp hdz with ⟨_, hj, _⟩ | ⟨hi, _⟩
        · exact hj
        · have := hall_i₀ d hd; omega
      exact hj₂.trans hj₁.symm
    have hu_ij : u.i = d₀.i ∧ u.j = d₀.j := by
      have h1 : d₀ ≤ u := hDu.1 hd₀
      have h2 : u ≤ ⟨d₀.i, d₀.j, ⊤⟩ := hDu.2 fun d hd ↦
        jiaPoset_le_iff.mpr (Or.inl ⟨hall_i₀ d hd, hall_j₀ d hd, le_top⟩)
      rcases jiaPoset_le_iff.mp h1 with ⟨hi₁, hj₁, _⟩ | ⟨hi₁, _⟩
      · exact ⟨hi₁.symm, hj₁.symm⟩
      · have h2i := jiaPoset_i_le_of_le h2
        change u.i ≤ d₀.i at h2i
        omega
    have hall_ij : ∀ d ∈ D, d.i = u.i ∧ d.j = u.j := fun d hd ↦
      ⟨(hall_i₀ d hd).trans hu_ij.1.symm, (hall_j₀ d hd).trans hu_ij.2.symm⟩
    have hum_top : u.m = ⊤ := by
      cases hum : u.m with
      | top => rfl
      | coe K =>
        exfalso
        rcases Nat.eq_zero_or_pos K with rfl | hpos
        · have hd₀u := jiaPoset_le_iff.mp (hDu.1 hd₀)
          rcases hd₀u with ⟨_, _, hm⟩ | ⟨hi, _⟩
          · rw [hum] at hm
            have hd₀m : d₀.m = (0 : WithTop ℕ) := le_antisymm hm bot_le
            exact huD
              (JiaPoset.ext (hall_ij d₀ hd₀).1 (hall_ij d₀ hd₀).2 (hd₀m.trans hum.symm) ▸ hd₀)
          · omega
        · have hlt_all : ∀ d ∈ D, d.m ≤ ((K - 1 : ℕ) : WithTop ℕ) := by
            intro d hd
            rcases jiaPoset_le_iff.mp (hDu.1 hd) with ⟨_, _, hm⟩ | ⟨hi, _⟩
            · rw [hum] at hm
              cases hdm : d.m with
              | top => exact False.elim (WithTop.not_top_le_coe K (hdm ▸ hm))
              | coe k =>
                rw [hdm] at hm
                have hkle : k ≤ K := WithTop.coe_le_coe.mp hm
                have hkne : k ≠ K := fun hkeq ↦ huD
                  (JiaPoset.ext (hall_ij d hd).1 (hall_ij d hd).2
                    (hdm.trans (hkeq ▸ hum.symm)) ▸ hd)
                have hlt_k : k ≤ K - 1 := by omega
                exact WithTop.coe_le_coe.mpr hlt_k
            · have := (hall_ij d hd).1; omega
          have hub_mem : (⟨u.i, u.j, ((K - 1 : ℕ) : WithTop ℕ)⟩ : JiaPoset) ∈ upperBounds D :=
            fun d hd ↦
              jiaPoset_le_iff.mpr (Or.inl ⟨(hall_ij d hd).1, (hall_ij d hd).2, hlt_all d hd⟩)
          rcases jiaPoset_le_iff.mp (hDu.2 hub_mem) with ⟨_, _, hm⟩ | ⟨hi, _⟩
          · rw [hum] at hm
            have hle : K ≤ K - 1 := WithTop.coe_le_coe.mp hm
            omega
          · change u.i = u.i + 1 at hi
            omega
    refine ⟨hall_ij, hum_top, fun M ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hsub : ∀ d ∈ D, d.m ≤ (M : WithTop ℕ) := fun d hd ↦ le_of_lt (hno d hd)
    have hub_mem : (⟨u.i, u.j, (M : WithTop ℕ)⟩ : JiaPoset) ∈ upperBounds D := fun d hd ↦
      jiaPoset_le_iff.mpr (Or.inl ⟨(hall_ij d hd).1, (hall_ij d hd).2, hsub d hd⟩)
    rcases jiaPoset_le_iff.mp (hDu.2 hub_mem) with ⟨_, _, hm⟩ | ⟨hi, _⟩
    · rw [hum_top] at hm
      exact WithTop.not_top_le_coe M hm
    · change u.i = u.i + 1 at hi
      omega

end JiaPosetDef

section JiaClosedHelpers

private lemma toScott_le_iff {a b : JiaPoset} :
    WithScott.toScott a ≤ WithScott.toScott b ↔ a ≤ b :=
  Iff.rfl

private lemma ofScott_le_iff {a b : WithScott JiaPoset} :
    WithScott.ofScott a ≤ WithScott.ofScott b ↔ a ≤ b :=
  Iff.rfl

private lemma closed_union_of_isIrreducible {α : Type*} [TopologicalSpace α] {A F₁ F₂ : Set α}
    (hA : IsIrreducible A) (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : A ⊆ F₁ ∪ F₂) :
    A ⊆ F₁ ∨ A ⊆ F₂ := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨x₁, hx₁A, hx₁F₁⟩ := Set.not_subset.mp hnot.1
  obtain ⟨x₂, hx₂A, hx₂F₂⟩ := Set.not_subset.mp hnot.2
  obtain ⟨y, hyA, hyF₁, hyF₂⟩ := hA.isPreirreducible F₁ᶜ F₂ᶜ hF₁.isOpen_compl hF₂.isOpen_compl
    ⟨x₁, hx₁A, hx₁F₁⟩ ⟨x₂, hx₂A, hx₂F₂⟩
  rcases hcov hyA with hy₁ | hy₂
  · exact hyF₁ hy₁
  · exact hyF₂ hy₂

/-- Order-theoretic characterization of closed subsets of `WithScott JiaPoset`. -/
theorem isClosed_withScott_jiaPoset_iff {F : Set (WithScott JiaPoset)} :
    IsClosed F ↔ IsLowerSet (WithScott.toScott ⁻¹' F) ∧
      ∀ ⦃D : Set JiaPoset⦄, D ⊆ WithScott.toScott ⁻¹' F → D.Nonempty →
        DirectedOn (· ≤ ·) D → ∀ ⦃u : JiaPoset⦄, IsLUB D u → u ∈ WithScott.toScott ⁻¹' F := by
  rw [← isOpen_compl_iff, Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  constructor
  · rintro ⟨hup, hdir⟩
    refine ⟨fun x y hyx hx ↦ by_contra fun hyFc ↦ hup (toScott_le_iff.mpr hyx) hyFc hx, ?_⟩
    intro D hDF hDne hDdir u hDu
    by_contra huF
    let D' : Set (WithScott JiaPoset) := WithScott.toScott '' D
    have hD'ne : D'.Nonempty := hDne.image _
    have hD'dir : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨WithScott.toScott c, Set.mem_image_of_mem _ hc,
        toScott_le_iff.mpr hac, toScott_le_iff.mpr hbc⟩
    have hD'lub : IsLUB D' (WithScott.toScott u) := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact toScott_le_iff.mpr (hDu.1 hd)
      · rw [← WithScott.toScott_ofScott b, toScott_le_iff]
        exact hDu.2 fun d hd ↦ toScott_le_iff.mp
          (by simpa using hb (Set.mem_image_of_mem WithScott.toScott hd))
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdFc⟩ := hdir (Set.mem_univ _) hD'ne hD'dir hD'lub huF
    exact hdFc (hDF hdD)
  · rintro ⟨hlow, hdc⟩
    refine ⟨fun x y hxy hx hy ↦ ?_, ?_⟩
    · have hyF : WithScott.ofScott y ∈ WithScott.toScott ⁻¹' F := by
        simpa using hy
      have hxF := hlow (ofScott_le_iff.mpr hxy) hyF
      simpa using hx hxF
    · intro D _ hDne hDdir u hDu huFc
      by_contra hall
      let D₀ : Set JiaPoset := WithScott.ofScott '' D
      have hD₀sub : D₀ ⊆ WithScott.toScott ⁻¹' F := by
        rintro _ ⟨d, hdD, rfl⟩
        by_contra hdFc
        exact hall ⟨d, hdD, by simpa using hdFc⟩
      have hD₀ne : D₀.Nonempty := hDne.image _
      have hD₀dir : DirectedOn (· ≤ ·) D₀ := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨WithScott.ofScott c, Set.mem_image_of_mem _ hc,
          ofScott_le_iff.mpr hac, ofScott_le_iff.mpr hbc⟩
      have hD₀lub : IsLUB D₀ (WithScott.ofScott u) := by
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rintro _ ⟨d, hd, rfl⟩
          exact ofScott_le_iff.mpr (hDu.1 hd)
        · rw [← WithScott.ofScott_toScott b, ofScott_le_iff]
          exact hDu.2 fun d hd ↦ ofScott_le_iff.mp
            (by simpa using hb (Set.mem_image_of_mem WithScott.ofScott hd))
      have huF := hdc hD₀sub hD₀ne hD₀dir hD₀lub
      exact huFc (by simpa using huF)

/-- Any subset of `WithScott JiaPoset` depending only on `(x.i, x.j)` and downward-closed across
consecutive levels is Scott-closed. -/
theorem isClosed_of_ij_pred (Q : ℕ → ℕ → Prop)
    (hstep : ∀ ⦃i j j' : ℕ⦄, Q (i + 1) j → Q i j') :
    IsClosed {x : WithScott JiaPoset | Q (WithScott.ofScott x).i (WithScott.ofScott x).j} := by
  rw [isClosed_withScott_jiaPoset_iff]
  refine ⟨?_, ?_⟩
  · intro x y hyx hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott] at hx ⊢
    rcases jiaPoset_le_iff.mp hyx with ⟨hi, hj, _⟩ | ⟨hi, _⟩
    · rwa [hi, hj]
    · exact hstep (hi ▸ hx)
  · intro D hDF hDne hDdir u hDu
    rcases jiaPoset_directed_isLUB_dichotomy hDdir hDne hDu with huD | ⟨hall, _, _⟩
    · exact hDF huD
    · obtain ⟨d₀, hd₀⟩ := hDne
      have hd₀F : Q d₀.i d₀.j := by
        simpa using hDF hd₀
      obtain ⟨hi, hj⟩ := hall d₀ hd₀
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott, ← hi, ← hj]
      exact hd₀F

/-- Sublevel sets `{x | x.i ≤ I}` are Scott-closed in `WithScott JiaPoset`. -/
theorem isClosed_level_le (I : ℕ) :
    IsClosed {x : WithScott JiaPoset | (WithScott.ofScott x).i ≤ I} :=
  isClosed_of_ij_pred (fun i _ ↦ i ≤ I) fun {i _ _} h ↦ by omega

private lemma isClosed_branch_eq (I J : ℕ) :
    IsClosed {x : WithScott JiaPoset |
      (WithScott.ofScott x).i < I ∨
        ((WithScott.ofScott x).i = I ∧ (WithScott.ofScott x).j = J)} :=
  isClosed_of_ij_pred (fun i j ↦ i < I ∨ (i = I ∧ j = J))
    fun {i _ _} h ↦ Or.inl (by rcases h with h | ⟨h, _⟩ <;> omega)

private lemma isClosed_level_diff (I J : ℕ) :
    IsClosed {x : WithScott JiaPoset |
      (WithScott.ofScott x).i ≤ I ∧
        ¬ ((WithScott.ofScott x).i = I ∧ (WithScott.ofScott x).j = J)} :=
  isClosed_of_ij_pred (fun i j ↦ i ≤ I ∧ ¬ (i = I ∧ j = J))
    fun {i _ _} ⟨h₁, _⟩ ↦ ⟨by omega, fun ⟨h₂, _⟩ ↦ by omega⟩

/-- Column supremum in `JiaPoset`: the chain `(I, J, k)` for `k : ℕ` has LUB `(I, J, ⊤)`. -/
theorem isLUB_col_jiaPoset (I J : ℕ) :
    IsLUB (Set.range fun k : ℕ ↦ (⟨I, J, (k : WithTop ℕ)⟩ : JiaPoset)) ⟨I, J, ⊤⟩ := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact jiaPoset_le_top_in_col I J k
  · rcases jiaPoset_le_iff.mp (hb ⟨0, rfl⟩) with ⟨hi, hj, _⟩ | ⟨hi, _⟩
    · have hbm : b.m = ⊤ := by
        cases hbm' : b.m with
        | top => rfl
        | coe K =>
          rcases jiaPoset_le_iff.mp (hb ⟨K + 1, rfl⟩) with ⟨_, _, hm⟩ | ⟨hi', _⟩
          · rw [hbm'] at hm
            have hle : K + 1 ≤ K := WithTop.coe_le_coe.mp hm
            omega
          · change b.i = I + 1 at hi'
            change I = b.i at hi
            omega
      exact jiaPoset_le_iff.mpr (Or.inl ⟨hi, hj, hbm ▸ le_rfl⟩)
    · exfalso
      rcases jiaPoset_le_iff.mp (hb ⟨b.j + 1, rfl⟩) with ⟨hi', _⟩ | ⟨_, hm, _⟩
      · change b.i = I + 1 at hi
        change I = b.i at hi'
        omega
      · have hle : b.j + 1 ≤ b.j := WithTop.coe_le_coe.mp hm
        omega

/-- Downward propagation in a Scott-closed subset `F` of `WithScott JiaPoset`: if level `L` has
arbitrarily large columns with `(L, j', ⊤) ∈ F`, then for every `i < L` and every `j : ℕ`,
`(i, j, ⊤) ∈ F`. -/
theorem descend_top_of_unbounded {F : Set (WithScott JiaPoset)} (hF : IsClosed F) :
    ∀ {L : ℕ}, (∀ m : ℕ, ∃ j' ≥ m, WithScott.toScott ⟨L, j', ⊤⟩ ∈ F) →
      ∀ ⦃i : ℕ⦄, i < L → ∀ j : ℕ, WithScott.toScott ⟨i, j, ⊤⟩ ∈ F := by
  have hF_props := isClosed_withScott_jiaPoset_iff.mp hF
  have hstep : ∀ {k : ℕ},
      (∀ m : ℕ, ∃ j' ≥ m, WithScott.toScott ⟨k + 1, j', ⊤⟩ ∈ F) →
      ∀ j : ℕ, WithScott.toScott ⟨k, j, ⊤⟩ ∈ F := by
    intro k hunb j
    let D : Set JiaPoset := Set.range fun m : ℕ ↦ (⟨k, j, (m : WithTop ℕ)⟩ : JiaPoset)
    have hDne : D.Nonempty := ⟨⟨k, j, 0⟩, 0, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
      exact ⟨⟨k, j, ((max m₁ m₂ : ℕ) : WithTop ℕ)⟩, ⟨max m₁ m₂, rfl⟩,
        jiaPoset_le_iff.mpr (Or.inl ⟨rfl, rfl, WithTop.coe_le_coe.mpr (le_max_left _ _)⟩),
        jiaPoset_le_iff.mpr (Or.inl ⟨rfl, rfl, WithTop.coe_le_coe.mpr (le_max_right _ _)⟩)⟩
    refine hF_props.2 ?_ hDne hDdir (isLUB_col_jiaPoset k j)
    rintro _ ⟨m, rfl⟩
    obtain ⟨j', hj'm, hj'F⟩ := hunb m
    exact hF_props.1 (jiaPoset_coe_le_next_top k j m hj'm) hj'F
  intro L
  induction L with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hunb i hi j
    have hall_k : ∀ j' : ℕ, WithScott.toScott ⟨k, j', ⊤⟩ ∈ F := hstep hunb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih (fun m ↦ ⟨m, le_rfl, hall_k m⟩) hlt j
    · exact hall_k j

end JiaClosedHelpers

section JiaHirr

private lemma isClosed_downSet_of_isolated_levels {A : Set (WithScott JiaPoset)} (hAcl : IsClosed A)
    {N₀ : ℕ} (hbdd_top : ∀ L > N₀, ∃ B : ℕ, ∀ j ≥ B, WithScott.toScott ⟨L, j, ⊤⟩ ∉ A)
    {P_lvl : ℕ → Prop} (hP_ge : ∀ n, P_lvl n → N₀ + 2 ≤ n)
    (hP_step : ∀ n, P_lvl n → ¬ P_lvl (n + 1)) :
    IsClosed {x : WithScott JiaPoset |
      ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P_lvl s.i ∧ WithScott.ofScott x ≤ s} := by
  have hA_props := isClosed_withScott_jiaPoset_iff.mp hAcl
  rw [isClosed_withScott_jiaPoset_iff]
  refine ⟨?_, ?_⟩
  · rintro x y hyx ⟨s, hsA, hsP, hxs⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott] at hxs ⊢
    exact ⟨s, hsA, hsP, hyx.trans hxs⟩
  · intro D hDsub hDne hDdir u hDu
    rcases jiaPoset_directed_isLUB_dichotomy hDdir hDne hDu with huD | ⟨hall_ij, hum_top, hunb_m⟩
    · exact hDsub huD
    · obtain ⟨d₀, hd₀⟩ := hDne
      obtain ⟨s₀, _, hs₀P, hd₀s₀⟩ :
          ∃ s₀ : JiaPoset, WithScott.toScott s₀ ∈ A ∧ P_lvl s₀.i ∧ d₀ ≤ s₀ := by
        simpa using hDsub hd₀
      have hui_gt : N₀ < u.i + 1 := by
        have h1 := hP_ge s₀.i hs₀P
        have h2 := jiaPoset_i_le_succ_of_le hd₀s₀
        have h3 := (hall_ij d₀ hd₀).1
        omega
      by_cases hPu : P_lvl u.i
      · have hnot_succ : ¬ P_lvl (u.i + 1) := hP_step u.i hPu
        have hDA : D ⊆ WithScott.toScott ⁻¹' A := by
          intro d hd
          obtain ⟨s, hsA, hsP, hds⟩ :
              ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P_lvl s.i ∧ d ≤ s := by
            simpa using hDsub hd
          rcases jiaPoset_le_iff.mp hds with _ | ⟨hsi, _⟩
          · exact hA_props.1 hds hsA
          · exact False.elim (hnot_succ ((hall_ij d hd).1 ▸ hsi ▸ hsP))
        have huA : WithScott.toScott u ∈ A := hA_props.2 hDA ⟨d₀, hd₀⟩ hDdir hDu
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott]
        exact ⟨u, huA, hPu, le_rfl⟩
      · exfalso
        obtain ⟨B, hB⟩ := hbdd_top (u.i + 1) hui_gt
        obtain ⟨d, hdD, hBd⟩ := hunb_m B
        obtain ⟨s, hsA, hsP, hds⟩ :
            ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P_lvl s.i ∧ d ≤ s := by
          simpa using hDsub hdD
        have hdi : d.i = u.i := (hall_ij d hdD).1
        rcases jiaPoset_le_iff.mp hds with ⟨hi, _⟩ | ⟨hsi, hdm, hsm⟩
        · exact hPu (hdi ▸ hi.symm ▸ hsP)
        · have hsj : B ≤ s.j := WithTop.coe_le_coe.mp (hBd.trans hdm)
          have hseq : s = ⟨u.i + 1, s.j, ⊤⟩ := JiaPoset.ext (hsi.trans (hdi ▸ rfl)) rfl hsm
          exact hB s.j hsj (hseq ▸ hsA)

/-- Every irreducible closed subset of $\Sigma P$ is either a principal ideal $\downarrow x$ for
some $x \in P$ or the entire space $P$: $\mathbf{IRR}(\Sigma P) = \{\downarrow x \mid x \in P\}
\cup \{P\}$. -/
theorem hirr_jiaPoset (A : Set (WithScott JiaPoset)) (hAirr : IsIrreducible A)
    (hAcl : IsClosed A) :
    (∃ x : JiaPoset, A = Set.Iic (WithScott.toScott x)) ∨ A = Set.univ := by
  classical
  have hA_props := isClosed_withScott_jiaPoset_iff.mp hAcl
  let A₀ : Set JiaPoset := WithScott.toScott ⁻¹' A
  by_cases hbdd : ∃ I : ℕ, ∀ x ∈ A₀, x.i ≤ I
  · let I := Nat.find hbdd
    have hI : ∀ x ∈ A₀, x.i ≤ I := Nat.find_spec hbdd
    have hexI : ∃ x₁ ∈ A₀, x₁.i = I := by
      by_contra hno
      push Not at hno
      rcases Nat.eq_zero_or_pos I with h0 | hpos
      · obtain ⟨x₀, hx₀⟩ := hAirr.nonempty
        have hx₀A₀ : WithScott.ofScott x₀ ∈ A₀ := by simpa [A₀] using hx₀
        have hx₀_le : (WithScott.ofScott x₀).i ≤ 0 := h0 ▸ hI _ hx₀A₀
        exact hno _ hx₀A₀ ((Nat.eq_zero_of_le_zero hx₀_le).trans h0.symm)
      · refine Nat.find_min hbdd (Nat.sub_lt hpos Nat.zero_lt_one) fun x hx ↦ ?_
        have h1 := hI x hx
        have h2 := hno x hx
        omega
    obtain ⟨x₁, hx₁A, hx₁i⟩ := hexI
    let J := x₁.j
    have hallJ : ∀ x ∈ A₀, x.i = I → x.j = J := by
      intro x hx hxi
      by_contra hxj
      have hcov :
          A ⊆ {z : WithScott JiaPoset |
                (WithScott.ofScott z).i < I ∨
                  ((WithScott.ofScott z).i = I ∧ (WithScott.ofScott z).j = J)} ∪
              {z : WithScott JiaPoset |
                (WithScott.ofScott z).i ≤ I ∧
                  ¬ ((WithScott.ofScott z).i = I ∧ (WithScott.ofScott z).j = J)} := by
        intro z hzA
        have hzA₀ : WithScott.ofScott z ∈ A₀ := by simpa [A₀] using hzA
        by_cases hzi : (WithScott.ofScott z).i = I
        · by_cases hzj : (WithScott.ofScott z).j = J
          · exact Or.inl (Or.inr ⟨hzi, hzj⟩)
          · exact Or.inr ⟨hI _ hzA₀, fun ⟨_, hj⟩ ↦ hzj hj⟩
        · exact Or.inl (Or.inl (lt_of_le_of_ne (hI _ hzA₀) hzi))
      rcases closed_union_of_isIrreducible hAirr
          (isClosed_branch_eq I J) (isClosed_level_diff I J) hcov with hsub₁ | hsub₂
      · have hx' : WithScott.toScott x ∈ A := hx
        rcases hsub₁ hx' with hlt | ⟨_, hj⟩
        · have hlt' : x.i < I := hlt
          omega
        · exact hxj hj
      · have hx₁' : WithScott.toScott x₁ ∈ A := hx₁A
        exact (hsub₂ hx₁').2 ⟨hx₁i, rfl⟩
    let colA : Set JiaPoset := {x ∈ A₀ | x.i = I}
    have hcolA_ne : colA.Nonempty := ⟨x₁, hx₁A, hx₁i⟩
    have hcolA_dir : DirectedOn (· ≤ ·) colA := by
      rintro a ⟨haA, hai⟩ b ⟨hbA, hbi⟩
      have haj : a.j = J := hallJ a haA hai
      have hbj : b.j = J := hallJ b hbA hbi
      rcases le_total a.m b.m with hm | hm
      · exact ⟨b, ⟨hbA, hbi⟩,
          jiaPoset_le_iff.mpr (Or.inl ⟨hai.trans hbi.symm, haj.trans hbj.symm, hm⟩), le_rfl⟩
      · exact ⟨a, ⟨haA, hai⟩, le_rfl,
          jiaPoset_le_iff.mpr (Or.inl ⟨hbi.trans hai.symm, hbj.trans haj.symm, hm⟩)⟩
    obtain ⟨u, hu_lub⟩ := jiaPoset_directed_has_sup colA hcolA_dir hcolA_ne
    have huA : u ∈ A₀ := hA_props.2 (fun _ (h : _ ∈ colA) ↦ h.1) hcolA_ne hcolA_dir hu_lub
    have hcol_sub : ∀ x ∈ A₀, x.i = I → x ≤ u := fun x hx hxi ↦ hu_lub.1 ⟨hx, hxi⟩
    left
    refine ⟨u, ?_⟩
    rcases Nat.eq_zero_or_pos I with h0 | hpos
    · ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzA₀ : WithScott.ofScott z ∈ A₀ := by simpa [A₀] using hz
        have hzi0 : (WithScott.ofScott z).i = I :=
          (Nat.eq_zero_of_le_zero (h0 ▸ hI _ hzA₀)).trans h0.symm
        exact ofScott_le_iff.mp (by simpa using hcol_sub _ hzA₀ hzi0)
      · have hle : WithScott.ofScott z ≤ u := by
          simpa using ofScott_le_iff.mpr hz
        simpa using hA_props.1 hle huA
    · have hcov :
          A ⊆ {z : WithScott JiaPoset | (WithScott.ofScott z).i ≤ I - 1} ∪
              Set.Iic (WithScott.toScott u) := by
        intro z hzA
        have hzA₀ : WithScott.ofScott z ∈ A₀ := by simpa [A₀] using hzA
        by_cases hzi : (WithScott.ofScott z).i = I
        · right
          simpa [Set.mem_Iic] using (toScott_le_iff.mpr (hcol_sub _ hzA₀ hzi))
        · left
          have h1 := hI _ hzA₀
          change (WithScott.ofScott z).i ≤ I - 1
          omega
      have hIic_closed : IsClosed (Set.Iic (WithScott.toScott u)) := by
        rw [← Topology.IsScott.closure_singleton (α := WithScott JiaPoset)]
        exact isClosed_closure
      rcases closed_union_of_isIrreducible hAirr
          (isClosed_level_le (I - 1)) hIic_closed hcov with hsub₁ | hsub₂
      · exfalso
        have hx₁' : WithScott.toScott x₁ ∈ A := hx₁A
        have h1 : x₁.i ≤ I - 1 := hsub₁ hx₁'
        omega
      · refine Set.Subset.antisymm hsub₂ fun z hz ↦ ?_
        have hle : WithScott.ofScott z ≤ u := by
          simpa using ofScott_le_iff.mpr hz
        simpa using hA_props.1 hle huA
  · push Not at hbdd
    right
    by_cases hunb_top :
        ∀ N : ℕ, ∃ L ≥ N, ∀ m : ℕ, ∃ j' ≥ m, WithScott.toScott ⟨L, j', ⊤⟩ ∈ A
    · ext z
      simp only [Set.mem_univ, iff_true]
      let z₀ := WithScott.ofScott z
      obtain ⟨L, hLz, hunbL⟩ := hunb_top (z₀.i + 1)
      have htopA : WithScott.toScott ⟨z₀.i, z₀.j, ⊤⟩ ∈ A :=
        descend_top_of_unbounded hAcl hunbL (by omega) z₀.j
      have hzle : z₀ ≤ ⟨z₀.i, z₀.j, ⊤⟩ := jiaPoset_le_top_in_col z₀.i z₀.j z₀.m
      have hz₀A : WithScott.toScott z₀ ∈ A := hA_props.1 hzle htopA
      simpa [z₀] using hz₀A
    · exfalso
      push Not at hunb_top
      obtain ⟨N₀, hN₀⟩ := hunb_top
      have hbdd_top : ∀ L > N₀, ∃ B : ℕ, ∀ j ≥ B, WithScott.toScott ⟨L, j, ⊤⟩ ∉ A :=
        fun L hL ↦ hN₀ L hL.le
      let F₀ : Set (WithScott JiaPoset) :=
        {x | (WithScott.ofScott x).i ≤ N₀ + 2}
      let P_even : ℕ → Prop := fun n ↦ N₀ + 2 ≤ n ∧ Even n
      let P_odd : ℕ → Prop := fun n ↦ N₀ + 2 ≤ n ∧ Odd n
      let C_even : Set (WithScott JiaPoset) :=
        {x | ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P_even s.i ∧ WithScott.ofScott x ≤ s}
      let C_odd : Set (WithScott JiaPoset) :=
        {x | ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P_odd s.i ∧ WithScott.ofScott x ≤ s}
      have hpar_not : ∀ n, Even n → ¬ Even (n + 1) := by
        intro n hev hsucc
        rcases hev with ⟨k, rfl⟩
        rcases hsucc with ⟨l, hl⟩
        omega
      have hodd_not : ∀ n, Odd n → ¬ Odd (n + 1) := by
        intro n hodd hsucc
        rcases hodd with ⟨k, rfl⟩
        rcases hsucc with ⟨l, hl⟩
        omega
      have hC_even : IsClosed C_even :=
        isClosed_downSet_of_isolated_levels hAcl hbdd_top (fun _ h ↦ h.1)
          (fun n ⟨_, hev⟩ ⟨_, hsucc⟩ ↦ hpar_not n hev hsucc)
      have hC_odd : IsClosed C_odd :=
        isClosed_downSet_of_isolated_levels hAcl hbdd_top (fun _ h ↦ h.1)
          (fun n ⟨_, ho⟩ ⟨_, hsucc⟩ ↦ hodd_not n ho hsucc)
      have hcov_par : A ⊆ (F₀ ∪ C_even) ∪ (F₀ ∪ C_odd) := by
        intro z hzA
        let z₀ := WithScott.ofScott z
        by_cases hle : z₀.i ≤ N₀ + 2
        · exact Or.inl (Or.inl hle)
        · have hge : N₀ + 2 ≤ z₀.i := by omega
          have hz₀A : WithScott.toScott z₀ ∈ A := by simpa [z₀] using hzA
          rcases Nat.even_or_odd z₀.i with hev | ho
          · exact Or.inl (Or.inr ⟨z₀, hz₀A, ⟨hge, hev⟩, le_rfl⟩)
          · exact Or.inr (Or.inr ⟨z₀, hz₀A, ⟨hge, ho⟩, le_rfl⟩)
      have hex_par :
          ∃ P₁ : ℕ → Prop,
            (∀ n, P₁ n → N₀ + 2 ≤ n) ∧
            (∀ n, P₁ n → ¬ P₁ (n + 1)) ∧
            A ⊆ F₀ ∪ {x | ∃ s : JiaPoset,
              WithScott.toScott s ∈ A ∧ P₁ s.i ∧ WithScott.ofScott x ≤ s} := by
        rcases closed_union_of_isIrreducible hAirr
            ((isClosed_level_le (N₀ + 2)).union hC_even)
            ((isClosed_level_le (N₀ + 2)).union hC_odd) hcov_par with h₁ | h₂
        · exact ⟨P_even, fun _ h ↦ h.1, fun n ⟨_, hev⟩ ⟨_, hsucc⟩ ↦ hpar_not n hev hsucc, h₁⟩
        · exact ⟨P_odd, fun _ h ↦ h.1, fun n ⟨_, ho⟩ ⟨_, hsucc⟩ ↦ hodd_not n ho hsucc, h₂⟩
      obtain ⟨P₁, hP₁_ge, hP₁_step, hA_sub₁⟩ := hex_par
      obtain ⟨y₁, hy₁A₀, hy₁i⟩ := hbdd (N₀ + 3)
      have hy₁A : WithScott.toScott y₁ ∈ A := hy₁A₀
      have hy₁_cone :
          ∃ s₁ : JiaPoset, WithScott.toScott s₁ ∈ A ∧ P₁ s₁.i ∧ y₁ ≤ s₁ := by
        rcases hA_sub₁ hy₁A with hF₀ | hcone
        · simp only [F₀, Set.mem_ofPred_eq, WithScott.ofScott_toScott] at hF₀
          omega
        · simpa using hcone
      obtain ⟨s₁, hs₁A, hs₁P, hy₁s₁⟩ := hy₁_cone
      let M := s₁.i
      have hM_gt : N₀ + 2 < M := by
        have := jiaPoset_i_le_of_le hy₁s₁
        omega
      let P₂ : ℕ → Prop := fun n ↦ P₁ n ∧ M + 2 ≤ n
      let C₂ : Set (WithScott JiaPoset) :=
        {x | ∃ s : JiaPoset, WithScott.toScott s ∈ A ∧ P₂ s.i ∧ WithScott.ofScott x ≤ s}
      have hC₂ : IsClosed C₂ :=
        isClosed_downSet_of_isolated_levels hAcl hbdd_top
          (fun n h ↦ hP₁_ge n h.1) (fun n h hsucc ↦ hP₁_step n h.1 hsucc.1)
      have hcov₂ : A ⊆ {x : WithScott JiaPoset | (WithScott.ofScott x).i ≤ M} ∪ C₂ := by
        intro z hzA
        rcases hA_sub₁ hzA with hF₀ | ⟨s, hsA, hsP, hzs⟩
        · left
          simp only [F₀, Set.mem_ofPred_eq] at hF₀
          change (WithScott.ofScott z).i ≤ M
          omega
        · by_cases hsM : s.i ≤ M
          · left
            exact (jiaPoset_i_le_of_le hzs).trans hsM
          · right
            have hne1 : s.i ≠ M + 1 := fun heq ↦ hP₁_step M hs₁P (heq ▸ hsP)
            exact ⟨s, hsA, ⟨hsP, by omega⟩, hzs⟩
      rcases closed_union_of_isIrreducible hAirr
          (isClosed_level_le M) hC₂ hcov₂ with hsub_le | hsub_gt
      · obtain ⟨y₂, hy₂A₀, hy₂i⟩ := hbdd M
        have hy₂' : WithScott.toScott y₂ ∈ A := hy₂A₀
        have hle : y₂.i ≤ M := hsub_le hy₂'
        omega
      · obtain ⟨s₂, _, ⟨_, hs₂M⟩, hs₁s₂⟩ :
            ∃ s₂ : JiaPoset, WithScott.toScott s₂ ∈ A ∧ P₂ s₂.i ∧ s₁ ≤ s₂ := by
          simpa [C₂] using hsub_gt hs₁A
        have h1 := jiaPoset_i_le_succ_of_le hs₁s₂
        change s₂.i ≤ M + 1 at h1
        omega

end JiaHirr

end

end Papers.arxiv_2305_00372
