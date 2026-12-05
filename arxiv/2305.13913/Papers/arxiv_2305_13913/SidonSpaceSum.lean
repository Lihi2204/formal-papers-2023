module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.SidonSpace

/-!
# Sums of Sidon Spaces

This module formalizes Proposition 2.6 of Li, Liu, and Mesnager
(`arXiv:2305.13913v1`), showing that if $U, V \le K$ are Sidon spaces over a finite field $F$
such that $(U + V)^2 = U^2 \oplus UV \oplus V^2$ and $\dim_F(U \cap \alpha V) \le 1$ for all
$\alpha \in K^\times$, then $U + V$ is also a Sidon space.

## Main declarations

* `Papers.arxiv_2305_13913.IsInternalDirectSum3`: internal direct sum of three subspaces.
* `Papers.arxiv_2305_13913.IsInternalDirectSum3.eq_of_add_eq`: unique component decomposition.
* `Papers.arxiv_2305_13913.disjoint_of_isInternalDirectSum3_mul`: disjointness $U \cap V = \bot$
  from $U^2 \oplus UV \oplus V^2$.
* `Papers.arxiv_2305_13913.IsSidonSpace.sup_of_directSum`: Proposition 2.6.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * `\label{prop2.6}`: `IsInternalDirectSum3`, `IsSidonSpace.sup_of_directSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section Proposition2_6

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Internal direct sum predicate for three $F$-subspaces $A, B, C \le K$:
$A \cap (B + C) = \bot$ and $B \cap C = \bot$. -/
def IsInternalDirectSum3 (A B C : Submodule F K) : Prop :=
  A ⊓ (B ⊔ C) = ⊥ ∧ B ⊓ C = ⊥

/-- Uniqueness of decomposition in an internal direct sum of three subspaces. -/
lemma IsInternalDirectSum3.eq_of_add_eq {A B C : Submodule F K}
    (h : IsInternalDirectSum3 A B C)
    {a₁ a₂ : K} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    {b₁ b₂ : K} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    {c₁ c₂ : K} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : a₁ + b₁ + c₁ = a₂ + b₂ + c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ha_sub : a₁ - a₂ = (b₂ - b₁) + (c₂ - c₁) := by
    calc a₁ - a₂ = (a₁ + b₁ + c₁) - a₂ - b₁ - c₁ := by ring
      _ = (a₂ + b₂ + c₂) - a₂ - b₁ - c₁ := by rw [heq]
      _ = (b₂ - b₁) + (c₂ - c₁) := by ring
  have ha_mem : a₁ - a₂ ∈ A ⊓ (B ⊔ C) :=
    ⟨A.sub_mem ha₁ ha₂, ha_sub ▸ Submodule.add_mem_sup (B.sub_mem hb₂ hb₁) (C.sub_mem hc₂ hc₁)⟩
  rw [h.1, Submodule.mem_bot, sub_eq_zero] at ha_mem
  have hbc_sub : b₁ - b₂ = c₂ - c₁ := by
    calc b₁ - b₂ = (a₁ + b₁ + c₁) - a₁ - b₂ - c₁ := by ring
      _ = (a₂ + b₂ + c₂) - a₂ - b₂ - c₁ := by rw [heq, ha_mem]
      _ = c₂ - c₁ := by ring
  have hbc_mem : b₁ - b₂ ∈ B ⊓ C := ⟨B.sub_mem hb₁ hb₂, hbc_sub ▸ C.sub_mem hc₂ hc₁⟩
  rw [h.2, Submodule.mem_bot, sub_eq_zero] at hbc_mem
  have hc_eq : c₁ = c₂ := by
    rw [hbc_mem, sub_self, eq_comm, sub_eq_zero] at hbc_sub
    exact hbc_sub.symm
  exact ⟨ha_mem, hbc_mem, hc_eq⟩

/-- An internal direct sum $U^2 \oplus UV \oplus V^2$ forces $U \cap V = \bot$ in a field $K$. -/
lemma disjoint_of_isInternalDirectSum3_mul {U V : Submodule F K}
    (h : IsInternalDirectSum3 (U * U) (U * V) (V * V)) :
    U ⊓ V = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rcases hw with ⟨hwU, hwV⟩
  have hw2_UU : w * w ∈ U * U := Submodule.mul_mem_mul hwU hwU
  have hw2_VV : w * w ∈ V * V := Submodule.mul_mem_mul hwV hwV
  have hw2_bot : w * w ∈ (U * U) ⊓ ((U * V) ⊔ (V * V)) :=
    ⟨hw2_UU, Submodule.mem_sup_right hw2_VV⟩
  rw [h.1, Submodule.mem_bot, mul_self_eq_zero] at hw2_bot
  simp [hw2_bot]

/-- **Proposition 2.6**: if $U, V \le K$ are Sidon spaces satisfying
$(U + V)^2 = U^2 \oplus UV \oplus V^2$ and $\dim_F(U \cap \alpha V) \le 1$ for all
$\alpha \in K^\times$, then $U + V$ is also a Sidon space. -/
theorem IsSidonSpace.sup_of_directSum [Finite K] {U V : Submodule F K}
    (hU : IsSidonSpace F U) (hV : IsSidonSpace F V)
    (hsum : IsInternalDirectSum3 (U * U) (U * V) (V * V))
    (hcross : ∀ α : Kˣ, Module.finrank F ↥(U ⊓ cyclicShift (α : K) V) ≤ 1) :
    IsSidonSpace F (U ⊔ V) := by
  have hUV_bot : U ⊓ V = ⊥ := disjoint_of_isInternalDirectSum3_mul hsum
  have hprod_UV := (finrank_inf_cyclicShift_le_one_iff U V).mp hcross
  have hsidon_U := (isSidonSpace_iff_exists_units_smul U).mp hU
  have hsidon_V := (isSidonSpace_iff_exists_units_smul V).mp hV
  rw [isSidonSpace_iff_exists_units_smul]
  intro x hx y hy x' hx' y' hy' hx0 hy0 hx'0 hy'0 hxy
  rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rcases Submodule.mem_sup.mp hx' with ⟨u₁', hu₁', v₁', hv₁', rfl⟩
  rcases Submodule.mem_sup.mp hy' with ⟨u₂', hu₂', v₂', hv₂', rfl⟩
  have hexp : u₁ * u₂ + (u₁ * v₂ + v₁ * u₂) + v₁ * v₂ =
      u₁' * u₂' + (u₁' * v₂' + v₁' * u₂') + v₁' * v₂' := by
    calc u₁ * u₂ + (u₁ * v₂ + v₁ * u₂) + v₁ * v₂
        = (u₁ + v₁) * (u₂ + v₂) := by ring
      _ = (u₁' + v₁') * (u₂' + v₂') := hxy
      _ = u₁' * u₂' + (u₁' * v₂' + v₁' * u₂') + v₁' * v₂' := by ring
  obtain ⟨hUU, hUV, hVV⟩ := hsum.eq_of_add_eq
    (Submodule.mul_mem_mul hu₁ hu₂) (Submodule.mul_mem_mul hu₁' hu₂')
    ((U * V).add_mem (Submodule.mul_mem_mul hu₁ hv₂)
      (mul_comm v₁ u₂ ▸ Submodule.mul_mem_mul hu₂ hv₁))
    ((U * V).add_mem (Submodule.mul_mem_mul hu₁' hv₂')
      (mul_comm v₁' u₂' ▸ Submodule.mul_mem_mul hu₂' hv₁'))
    (Submodule.mul_mem_mul hv₁ hv₂) (Submodule.mul_mem_mul hv₁' hv₂') hexp
  have hUV_symm : ∀ a ∈ U, ∀ c ∈ U, ∀ b ∈ V, ∀ d ∈ V,
      a ≠ 0 → c ≠ 0 → b ≠ 0 → d ≠ 0 → a * b = c * d →
        (∃ r : Fˣ, r • a = c) ∧ (∃ s : Fˣ, s • b = d) := by
    intro a ha c hc b hb d hd _ hc0 _ hd0 hab
    obtain ⟨hac, hbd⟩ := hprod_UV a ha c hc b hb d hd ‹a ≠ 0› hc0 ‹b ≠ 0› hd0 hab
    exact ⟨(span_singleton_eq_iff_exists_units_smul hc0).mp hac,
      (span_singleton_eq_iff_exists_units_smul hd0).mp hbd⟩
  have hcase_u1_zero : ∀ {v₁ u₂ v₂ u₁' v₁' u₂' v₂' : K},
      v₁ ∈ V → u₂ ∈ U → v₂ ∈ V → u₁' ∈ U → v₁' ∈ V → u₂' ∈ U → v₂' ∈ V →
      v₁ ≠ 0 → u₂ + v₂ ≠ 0 → u₁' + v₁' ≠ 0 → u₂' + v₂' ≠ 0 →
      0 * u₂ = u₁' * u₂' →
      0 * v₂ + v₁ * u₂ = u₁' * v₂' + v₁' * u₂' →
      v₁ * v₂ = v₁' * v₂' →
      ((∃ r : Fˣ, r • (0 + v₁) = u₁' + v₁') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₂' + v₂')) ∨
      ((∃ r : Fˣ, r • (0 + v₁) = u₂' + v₂') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₁' + v₁')) := by
    intro v₁ u₂ v₂ u₁' v₁' u₂' v₂' hv₁ hu₂ hv₂ hu₁' hv₁' hu₂' hv₂'
      hv₁0 hy0 hx'0 hy'0 hUU0 hUV0 hVV0
    have hsub : ∀ {u₁'' v₁'' u₂'' v₂'' : K},
        u₁'' ∈ U → v₁'' ∈ V → u₂'' ∈ U → v₂'' ∈ V →
        u₁'' = 0 → u₁'' + v₁'' ≠ 0 → u₂'' + v₂'' ≠ 0 →
        v₁ * u₂ = u₁'' * v₂'' + v₁'' * u₂'' →
        v₁ * v₂ = v₁'' * v₂'' →
        ((∃ r : Fˣ, r • (0 + v₁) = u₁'' + v₁'') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₂'' + v₂'')) ∨
        ((∃ r : Fˣ, r • (0 + v₁) = u₂'' + v₂'') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₁'' + v₁'')) := by
      intro u₁'' v₁'' u₂'' v₂'' hu₁'' hv₁'' hu₂'' hv₂'' hu₁''0 hx''0 hy''0 hUV'' hVV''
      subst hu₁''0
      simp only [zero_add, zero_mul] at hx''0 hUV'' ⊢
      rcases eq_or_ne u₂ 0 with hu₂0 | hu₂_ne
      · subst hu₂0
        simp only [zero_add, mul_zero] at hy0 hUV'' ⊢
        have hu₂''0 : u₂'' = 0 := by
          rcases mul_eq_zero.mp hUV''.symm with hv₁''0 | hu₂''0
          · exact absurd hv₁''0 hx''0
          · exact hu₂''0
        subst hu₂''0
        simp only [zero_add] at hy''0 ⊢
        exact hsidon_V v₁ hv₁ v₂ hv₂ v₁'' hv₁'' v₂'' hv₂'' hv₁0 hy0 hx''0 hy''0 hVV''
      · have hu₂''_ne : u₂'' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hUV''
          rcases mul_eq_zero.mp hUV'' with h | h
          · exact hv₁0 h
          · exact hu₂_ne h
        rcases eq_or_ne v₂ 0 with hv₂0 | hv₂_ne
        · subst hv₂0
          simp only [add_zero, mul_zero] at hy0 hVV'' ⊢
          have hv₂''0 : v₂'' = 0 := by
            rcases mul_eq_zero.mp hVV''.symm with h | h
            · exact absurd h hx''0
            · exact h
          subst hv₂''0
          simp only [add_zero] at hy''0 ⊢
          obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₂ hu₂ u₂'' hu₂'' v₁ hv₁ v₁'' hv₁''
            hu₂_ne hu₂''_ne hv₁0 hx''0 (by simpa [mul_comm] using hUV'')
          exact Or.inl ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
        · have hv₂''_ne : v₂'' ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hVV''
            rcases mul_eq_zero.mp hVV'' with h | h
            · exact hv₁0 h
            · exact hv₂_ne h
          obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₂ hu₂ u₂'' hu₂'' v₁ hv₁ v₁'' hv₁''
            hu₂_ne hu₂''_ne hv₁0 hx''0 (by simpa [mul_comm] using hUV'')
          left
          refine ⟨⟨s, hs⟩, ⟨r, ?_⟩⟩
          rw [smul_add, hr]
          congr 1
          apply mul_left_cancel₀ hx''0
          have hs' : algebraMap F K s * v₁ = v₁'' := by rwa [Units.smul_def, Algebra.smul_def] at hs
          have hrs : algebraMap F K r * algebraMap F K s = 1 := by
            apply mul_right_cancel₀ (mul_ne_zero hu₂_ne hv₁0)
            have hr' : algebraMap F K r * u₂ = u₂'' := by
              rwa [Units.smul_def, Algebra.smul_def] at hr
            calc (algebraMap F K r * algebraMap F K s) * (u₂ * v₁)
                = (algebraMap F K r * u₂) * (algebraMap F K s * v₁) := by ring
              _ = u₂'' * v₁'' := by rw [hr', hs']
              _ = v₁'' * u₂'' := mul_comm _ _
              _ = v₁ * u₂ := hUV''.symm
              _ = 1 * (u₂ * v₁) := by ring
          calc v₁'' * (r • v₂) = (algebraMap F K s * v₁) * (algebraMap F K r * v₂) := by
                rw [Units.smul_def, Algebra.smul_def, ← hs']
            _ = (algebraMap F K r * algebraMap F K s) * (v₁ * v₂) := by ring
            _ = 1 * (v₁'' * v₂'') := by rw [hrs, hVV'']
            _ = v₁'' * v₂'' := one_mul _
    rcases mul_eq_zero.mp (hUU0.symm.trans (zero_mul u₂)) with hu₁'0 | hu₂'0
    · exact hsub hu₁' hv₁' hu₂' hv₂' hu₁'0 hx'0 hy'0 (by simpa using hUV0) hVV0
    · have hsw := hsub hu₂' hv₂' hu₁' hv₁' hu₂'0 hy'0 hx'0
        (by simpa [add_comm, mul_comm] using hUV0) (by simpa [mul_comm] using hVV0)
      rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
  rcases eq_or_ne u₁ 0 with hu₁0 | hu₁_ne
  · subst hu₁0
    have hv₁0 : v₁ ≠ 0 := by rintro rfl; simp at hx0
    exact hcase_u1_zero hv₁ hu₂ hv₂ hu₁' hv₁' hu₂' hv₂' hv₁0 hy0 hx'0 hy'0 hUU hUV hVV
  rcases eq_or_ne u₂ 0 with hu₂0 | hu₂_ne
  · subst hu₂0
    have hv₂0 : v₂ ≠ 0 := by rintro rfl; simp at hy0
    have hsw := hcase_u1_zero hv₂ hu₁ hv₁ hu₂' hv₂' hu₁' hv₁' hv₂0 hx0 hy'0 hx'0
      (by simpa [mul_comm] using hUU)
      (by simpa [add_comm, mul_comm] using hUV)
      (by simpa [mul_comm] using hVV)
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  rcases eq_or_ne v₁ 0 with hv₁0 | hv₁_ne
  · subst hv₁0
    simp only [add_zero, zero_mul] at hx0 hUV hVV ⊢
    rcases mul_eq_zero.mp hVV.symm with hv₁'0 | hv₂'0
    · subst hv₁'0
      simp only [add_zero, zero_mul] at hx'0 hUV ⊢
      rcases eq_or_ne v₂ 0 with hv₂0 | hv₂_ne
      · subst hv₂0
        simp only [add_zero, mul_zero] at hy0 hUV ⊢
        have hv₂'0 : v₂' = 0 := by
          rcases mul_eq_zero.mp hUV.symm with h | h
          · exact absurd h hx'0
          · exact h
        subst hv₂'0
        simp only [add_zero] at hy'0 ⊢
        exact hsidon_U u₁ hu₁ u₂ hu₂ u₁' hu₁' u₂' hu₂' hu₁_ne hy0 hx'0 hy'0 hUU
      · have hv₂'_ne : v₂' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hUV
          rcases mul_eq_zero.mp hUV with h | h
          · exact hu₁_ne h
          · exact hv₂_ne h
        obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₁ hu₁ u₁' hu₁' v₂ hv₂ v₂' hv₂'
          hu₁_ne hx'0 hv₂_ne hv₂'_ne hUV
        left
        refine ⟨⟨r, hr⟩, ⟨s, ?_⟩⟩
        rw [smul_add, hs]
        congr 1
        apply mul_left_cancel₀ hx'0
        have hr' : algebraMap F K r * u₁ = u₁' := by rwa [Units.smul_def, Algebra.smul_def] at hr
        have hrs : algebraMap F K r * algebraMap F K s = 1 := by
          apply mul_right_cancel₀ (mul_ne_zero hu₁_ne hv₂_ne)
          have hs' : algebraMap F K s * v₂ = v₂' := by rwa [Units.smul_def, Algebra.smul_def] at hs
          calc (algebraMap F K r * algebraMap F K s) * (u₁ * v₂)
              = (algebraMap F K r * u₁) * (algebraMap F K s * v₂) := by ring
            _ = u₁' * v₂' := by rw [hr', hs']
            _ = u₁ * v₂ := hUV.symm
            _ = 1 * (u₁ * v₂) := by ring
        calc u₁' * (s • u₂) = (algebraMap F K r * u₁) * (algebraMap F K s * u₂) := by
              rw [Units.smul_def, Algebra.smul_def, ← hr']
          _ = (algebraMap F K r * algebraMap F K s) * (u₁ * u₂) := by ring
          _ = 1 * (u₁' * u₂') := by rw [hrs, hUU]
          _ = u₁' * u₂' := one_mul _
    · subst hv₂'0
      simp only [add_zero, zero_add, mul_zero] at hy'0 hUV ⊢
      rcases eq_or_ne v₂ 0 with hv₂0 | hv₂_ne
      · subst hv₂0
        simp only [add_zero, mul_zero] at hy0 hUV ⊢
        have hv₁'0 : v₁' = 0 := by
          rcases mul_eq_zero.mp hUV.symm with h | h
          · exact h
          · exact absurd h hy'0
        subst hv₁'0
        simp only [add_zero] at hx'0 ⊢
        exact hsidon_U u₁ hu₁ u₂ hu₂ u₁' hu₁' u₂' hu₂' hu₁_ne hy0 hx'0 hy'0 hUU
      · have hv₁'_ne : v₁' ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hUV
          rcases mul_eq_zero.mp hUV with h | h
          · exact hu₁_ne h
          · exact hv₂_ne h
        obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₁ hu₁ u₂' hu₂' v₂ hv₂ v₁' hv₁'
          hu₁_ne hy'0 hv₂_ne hv₁'_ne (by simpa [mul_comm] using hUV)
        right
        refine ⟨⟨r, hr⟩, ⟨s, ?_⟩⟩
        rw [smul_add, hs]
        congr 1
        apply mul_left_cancel₀ hy'0
        have hr' : algebraMap F K r * u₁ = u₂' := by rwa [Units.smul_def, Algebra.smul_def] at hr
        have hrs : algebraMap F K r * algebraMap F K s = 1 := by
          apply mul_right_cancel₀ (mul_ne_zero hu₁_ne hv₂_ne)
          have hs' : algebraMap F K s * v₂ = v₁' := by rwa [Units.smul_def, Algebra.smul_def] at hs
          calc (algebraMap F K r * algebraMap F K s) * (u₁ * v₂)
              = (algebraMap F K r * u₁) * (algebraMap F K s * v₂) := by ring
            _ = u₂' * v₁' := by rw [hr', hs']
            _ = v₁' * u₂' := mul_comm _ _
            _ = u₁ * v₂ := hUV.symm
            _ = 1 * (u₁ * v₂) := by ring
        calc u₂' * (s • u₂) = (algebraMap F K r * u₁) * (algebraMap F K s * u₂) := by
              rw [Units.smul_def, Algebra.smul_def, ← hr']
          _ = (algebraMap F K r * algebraMap F K s) * (u₁ * u₂) := by ring
          _ = 1 * (u₁' * u₂') := by rw [hrs, hUU]
          _ = u₂' * u₁' := by rw [one_mul, mul_comm]
  rcases eq_or_ne v₂ 0 with hv₂0 | hv₂_ne
  · subst hv₂0
    simp only [add_zero, mul_zero] at hy0 hUV hVV ⊢
    rcases mul_eq_zero.mp hVV.symm with hv₁'0 | hv₂'0
    · subst hv₁'0
      simp only [add_zero, zero_add, zero_mul] at hx'0 hUV ⊢
      have hv₂'_ne : v₂' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hUV
        rcases mul_eq_zero.mp hUV with h | h
        · exact hv₁_ne h
        · exact hu₂_ne h
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₂ hu₂ u₁' hu₁' v₁ hv₁ v₂' hv₂'
        hu₂_ne hx'0 hv₁_ne hv₂'_ne (by simpa [mul_comm] using hUV)
      right
      refine ⟨⟨s, ?_⟩, ⟨r, hr⟩⟩
      rw [smul_add, hs]
      congr 1
      apply mul_left_cancel₀ hx'0
      have hr' : algebraMap F K r * u₂ = u₁' := by rwa [Units.smul_def, Algebra.smul_def] at hr
      have hrs : algebraMap F K r * algebraMap F K s = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero hu₂_ne hv₁_ne)
        have hs' : algebraMap F K s * v₁ = v₂' := by rwa [Units.smul_def, Algebra.smul_def] at hs
        calc (algebraMap F K r * algebraMap F K s) * (u₂ * v₁)
            = (algebraMap F K r * u₂) * (algebraMap F K s * v₁) := by ring
          _ = u₁' * v₂' := by rw [hr', hs']
          _ = v₁ * u₂ := hUV.symm
          _ = u₂ * v₁ := mul_comm _ _
          _ = 1 * (u₂ * v₁) := by ring
      calc u₁' * (s • u₁) = (algebraMap F K r * u₂) * (algebraMap F K s * u₁) := by
            rw [Units.smul_def, Algebra.smul_def, ← hr']
        _ = (algebraMap F K r * algebraMap F K s) * (u₁ * u₂) := by ring
        _ = 1 * (u₁' * u₂') := by rw [hrs, hUU]
        _ = u₁' * u₂' := one_mul _
    · subst hv₂'0
      simp only [add_zero, zero_add, mul_zero] at hy'0 hUV ⊢
      have hv₁'_ne : v₁' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hUV
        rcases mul_eq_zero.mp hUV with h | h
        · exact hv₁_ne h
        · exact hu₂_ne h
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hUV_symm u₂ hu₂ u₂' hu₂' v₁ hv₁ v₁' hv₁'
        hu₂_ne hy'0 hv₁_ne hv₁'_ne (by simpa [mul_comm] using hUV)
      left
      refine ⟨⟨s, ?_⟩, ⟨r, hr⟩⟩
      rw [smul_add, hs]
      congr 1
      apply mul_left_cancel₀ hy'0
      have hr' : algebraMap F K r * u₂ = u₂' := by rwa [Units.smul_def, Algebra.smul_def] at hr
      have hrs : algebraMap F K r * algebraMap F K s = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero hu₂_ne hv₁_ne)
        have hs' : algebraMap F K s * v₁ = v₁' := by rwa [Units.smul_def, Algebra.smul_def] at hs
        calc (algebraMap F K r * algebraMap F K s) * (u₂ * v₁)
            = (algebraMap F K r * u₂) * (algebraMap F K s * v₁) := by ring
          _ = u₂' * v₁' := by rw [hr', hs']
          _ = v₁' * u₂' := mul_comm _ _
          _ = v₁ * u₂ := hUV.symm
          _ = u₂ * v₁ := mul_comm _ _
          _ = 1 * (u₂ * v₁) := by ring
      calc u₂' * (s • u₁) = (algebraMap F K r * u₂) * (algebraMap F K s * u₁) := by
            rw [Units.smul_def, Algebra.smul_def, ← hr']
        _ = (algebraMap F K r * algebraMap F K s) * (u₁ * u₂) := by ring
        _ = 1 * (u₁' * u₂') := by rw [hrs, hUU]
        _ = u₂' * u₁' := by rw [one_mul, mul_comm]
  have hu₁'_ne : u₁' ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hUU
    rcases mul_eq_zero.mp hUU with h | h
    · exact hu₁_ne h
    · exact hu₂_ne h
  have hu₂'_ne : u₂' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hUU
    rcases mul_eq_zero.mp hUU with h | h
    · exact hu₁_ne h
    · exact hu₂_ne h
  have hv₁'_ne : v₁' ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hVV
    rcases mul_eq_zero.mp hVV with h | h
    · exact hv₁_ne h
    · exact hv₂_ne h
  have hv₂'_ne : v₂' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hVV
    rcases mul_eq_zero.mp hVV with h | h
    · exact hv₁_ne h
    · exact hv₂_ne h
  have hgeneric : ∀ {u₁'' v₁'' u₂'' v₂'' : K},
      u₁'' ∈ U → v₁'' ∈ V → u₂'' ∈ U → v₂'' ∈ V →
      u₁'' ≠ 0 → v₁'' ≠ 0 → u₂'' ≠ 0 → v₂'' ≠ 0 →
      u₁ * u₂ = u₁'' * u₂'' →
      u₁ * v₂ + v₁ * u₂ = u₁'' * v₂'' + v₁'' * u₂'' →
      v₁ * v₂ = v₁'' * v₂'' →
      (∃ r : Fˣ, r • u₁'' = u₁) ∧ (∃ s : Fˣ, s • u₂'' = u₂) →
      ((∃ r : Fˣ, r • (u₁ + v₁) = u₁'' + v₁'') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₂'' + v₂'')) ∨
      ((∃ r : Fˣ, r • (u₁ + v₁) = u₂'' + v₂'') ∧ (∃ s : Fˣ, s • (u₂ + v₂) = u₁'' + v₁'')) := by
    intro u₁'' v₁'' u₂'' v₂'' hu₁'' hv₁'' hu₂'' hv₂'' hu₁''0 hv₁''0 hu₂''0 hv₂''0
      hUU'' hUV'' hVV'' ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩
    have hlam_mu : lam * mu = 1 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_one]
      apply (algebraMap F K).injective
      apply mul_right_cancel₀ (mul_ne_zero hu₁''0 hu₂''0)
      calc algebraMap F K ((lam : F) * (mu : F)) * (u₁'' * u₂'')
          = (algebraMap F K lam * u₁'') * (algebraMap F K mu * u₂'') := by
            rw [map_mul]; ring
        _ = u₁ * u₂ := by
            rw [← Algebra.smul_def, ← Algebra.smul_def,
              ← Units.smul_def, ← Units.smul_def, hlam, hmu]
        _ = u₁'' * u₂'' := hUU''
        _ = algebraMap F K 1 * (u₁'' * u₂'') := by rw [map_one, one_mul]
    rcases hsidon_V v₁ hv₁ v₂ hv₂ v₁'' hv₁'' v₂'' hv₂'' hv₁_ne hv₂_ne hv₁''0 hv₂''0 hVV'' with
      ⟨⟨alp_inv, halp_inv⟩, ⟨bet_inv, hbet_inv⟩⟩ |
      ⟨⟨alp_inv, halp_inv⟩, ⟨bet_inv, hbet_inv⟩⟩
    · let alp : Fˣ := alp_inv⁻¹
      let bet : Fˣ := bet_inv⁻¹
      have halp : alp • v₁'' = v₁ := by
        rw [← halp_inv, inv_smul_smul]
      have hbet : bet • v₂'' = v₂ := by
        rw [← hbet_inv, inv_smul_smul]
      have halp_bet : alp * bet = 1 := by
        apply Units.ext
        rw [Units.val_mul, Units.val_one]
        apply (algebraMap F K).injective
        apply mul_right_cancel₀ (mul_ne_zero hv₁''0 hv₂''0)
        calc algebraMap F K ((alp : F) * (bet : F)) * (v₁'' * v₂'')
            = (algebraMap F K alp * v₁'') * (algebraMap F K bet * v₂'') := by
              rw [map_mul]; ring
          _ = v₁ * v₂ := by
              rw [← Algebra.smul_def, ← Algebra.smul_def,
                ← Units.smul_def, ← Units.smul_def, halp, hbet]
          _ = v₁'' * v₂'' := hVV''
          _ = algebraMap F K 1 * (v₁'' * v₂'') := by rw [map_one, one_mul]
      have hlin : ((lam * bet : Fˣ) - 1 : F) • (u₁'' * v₂'') +
          ((alp * mu : Fˣ) - 1 : F) • (u₂'' * v₁'') = 0 := by
        have hsub_eq : (u₁ * v₂ + v₁ * u₂) - (u₁'' * v₂'' + v₁'' * u₂'') = 0 :=
          sub_eq_zero.mpr hUV''
        have h1 : u₁ * v₂ = (lam * bet : Fˣ) • (u₁'' * v₂'') := by
          rw [← hlam, ← hbet, Units.smul_def, Units.smul_def, Units.smul_def,
            Units.val_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        have h2 : v₁ * u₂ = (alp * mu : Fˣ) • (u₂'' * v₁'') := by
          rw [← halp, ← hmu, Units.smul_def, Units.smul_def, Units.smul_def,
            Units.val_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        rw [h1, h2] at hsub_eq
        simp only [sub_smul, one_smul]
        calc (↑(lam * bet) • (u₁'' * v₂'') - u₁'' * v₂'') +
              (↑(alp * mu) • (u₂'' * v₁'') - u₂'' * v₁'')
            = (↑(lam * bet) • (u₁'' * v₂'') + ↑(alp * mu) • (u₂'' * v₁'')) -
                (u₁'' * v₂'' + v₁'' * u₂'') := by rw [mul_comm v₁'' u₂'']; ring
          _ = 0 := hsub_eq
      rcases eq_or_ne (lam * bet) 1 with hlb | hlb
      · have hlam_alp : lam = alp := by
          calc lam = lam * (alp * bet) := by rw [halp_bet, mul_one]
            _ = (lam * bet) * alp := by rw [mul_comm alp bet, mul_assoc]
            _ = alp := by rw [hlb, one_mul]
        have hmu_bet : mu = bet := by
          calc mu = 1 * mu := (one_mul mu).symm
            _ = (alp * bet) * mu := by rw [halp_bet]
            _ = (lam * bet) * mu := by rw [hlam_alp]
            _ = (lam * mu) * bet := by rw [mul_right_comm]
            _ = 1 * bet := by rw [hlam_mu]
            _ = bet := one_mul bet
        left
        refine ⟨⟨lam⁻¹, ?_⟩, ⟨mu⁻¹, ?_⟩⟩
        · rw [smul_add, ← hlam, hlam_alp, ← halp, inv_smul_smul, inv_smul_smul]
        · rw [smul_add, ← hmu, hmu_bet, ← hbet, inv_smul_smul, inv_smul_smul]
      · have hlb0 : ((lam * bet : Fˣ) : F) - 1 ≠ 0 :=
          sub_ne_zero.mpr (fun h ↦ hlb (Units.ext h))
        let c : F := -(((alp * mu : Fˣ) : F) - 1) / (((lam * bet : Fˣ) : F) - 1)
        have hcross_eq : u₁'' * v₂'' = (c • u₂'') * v₁'' := by
          have h1 : (((lam * bet : Fˣ) : F) - 1) • (u₁'' * v₂'') =
              (-(((alp * mu : Fˣ) : F) - 1)) • (u₂'' * v₁'') := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hlin
          have h2 := congrArg ((((lam * bet : Fˣ) : F) - 1)⁻¹ • ·) h1
          rw [inv_smul_smul₀ hlb0, smul_smul] at h2
          simpa [c, div_eq_inv_mul, smul_mul_assoc] using h2
        have hc0 : c ≠ 0 := by
          intro hc
          rw [hc, zero_smul, zero_mul] at hcross_eq
          rcases mul_eq_zero.mp hcross_eq with h | h
          · exact hu₁''0 h
          · exact hv₂''0 h
        obtain ⟨⟨gam, hgam⟩, ⟨del, hdel⟩⟩ := hUV_symm u₁'' hu₁'' (c • u₂'') (U.smul_mem c hu₂'')
          v₂'' hv₂'' v₁'' hv₁'' hu₁''0 (smul_ne_zero hc0 hu₂''0) hv₂''0 hv₁''0 hcross_eq
        have hmu_eq : (mu : F) = (lam : F)⁻¹ := by
          have := congrArg Units.val hlam_mu
          simp only [Units.val_mul, Units.val_one] at this
          exact eq_inv_of_mul_eq_one_right this
        have hbet_eq : (bet : F) = (alp : F)⁻¹ := by
          have := congrArg Units.val halp_bet
          simp only [Units.val_mul, Units.val_one] at this
          exact eq_inv_of_mul_eq_one_right this
        have hc_val : c = (alp : F) / (lam : F) := by
          dsimp [c]
          simp only [hmu_eq, hbet_eq]
          have hlam0 : (lam : F) ≠ 0 := lam.ne_zero
          have halp0 : (alp : F) ≠ 0 := alp.ne_zero
          have hne_la : (lam : F) ≠ (alp : F) := by
            intro heq
            apply hlb
            ext
            simp [hbet_eq, heq]
          field_simp [hlam0, halp0]
          ring
        have hmul_eq : (1 : F) • (u₁'' * v₂'') = ((gam : F) * (del : F)) • (u₁'' * v₂'') := by
          calc (1 : F) • (u₁'' * v₂'') = u₁'' * v₂'' := one_smul _ _
            _ = (c • u₂'') * v₁'' := hcross_eq
            _ = ((gam : F) • u₁'') * ((del : F) • v₂'') := by
              rw [← Units.smul_def, ← Units.smul_def, hgam, hdel]
            _ = ((gam : F) * (del : F)) • (u₁'' * v₂'') := by
              simp [Algebra.smul_def]; ring
        have hgd1 : (gam : F) * (del : F) = 1 := by
          apply (algebraMap F K).injective
          apply mul_right_cancel₀ (mul_ne_zero hu₁''0 hv₂''0)
          calc algebraMap F K ((gam : F) * (del : F)) * (u₁'' * v₂'')
              = ((gam : F) * (del : F)) • (u₁'' * v₂'') := (Algebra.smul_def _ _).symm
            _ = (1 : F) • (u₁'' * v₂'') := hmul_eq.symm
            _ = algebraMap F K 1 * (u₁'' * v₂'') := Algebra.smul_def _ _
        have hu₂''_eq : u₂'' = ((gam : F) * (lam : F) * (alp : F)⁻¹) • u₁'' := by
          have h1 : u₂'' = (c⁻¹ * (gam : F)) • u₁'' := by
            rw [mul_smul, ← Units.smul_def, hgam, inv_smul_smul₀ hc0]
          rw [h1, hc_val, inv_div]
          ring_nf
        have hv₂''_eq : v₂'' = (gam : F) • v₁'' := by
          rw [← hdel, Units.smul_def, smul_smul, hgd1, one_smul]
        have hc1 : ((gam * alp⁻¹ : Fˣ) : F) * (lam : F) = (gam : F) * (lam : F) * (alp : F)⁻¹ := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          ring
        have hc2 : ((gam * alp⁻¹ : Fˣ) : F) * (alp : F) = (gam : F) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have halp0 : (alp : F) ≠ 0 := alp.ne_zero
          field_simp [halp0]
        have hc3 : (((alp * gam⁻¹ : Fˣ) : F) * (lam : F)⁻¹) *
            ((gam : F) * (lam : F) * (alp : F)⁻¹) = 1 := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have hlam0 : (lam : F) ≠ 0 := lam.ne_zero
          have halp0 : (alp : F) ≠ 0 := alp.ne_zero
          have hgam0 : (gam : F) ≠ 0 := gam.ne_zero
          field_simp [hlam0, halp0, hgam0]
        have hc4 : ((alp * gam⁻¹ : Fˣ) : F) * ((alp : F)⁻¹ * (gam : F)) = 1 := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have halp0 : (alp : F) ≠ 0 := alp.ne_zero
          have hgam0 : (gam : F) ≠ 0 := gam.ne_zero
          field_simp [halp0, hgam0]
        right
        refine ⟨⟨gam * alp⁻¹, ?_⟩, ⟨alp * gam⁻¹, ?_⟩⟩
        · rw [Units.smul_def, ← hlam, ← halp, Units.smul_def, Units.smul_def,
            smul_add, smul_smul, smul_smul, hu₂''_eq, hv₂''_eq, hc1, hc2]
        · rw [Units.smul_def, ← hmu, ← hbet, Units.smul_def, Units.smul_def,
            hmu_eq, hbet_eq, hu₂''_eq, hv₂''_eq,
            smul_add, smul_smul, smul_smul,
            smul_smul, smul_smul, ← mul_assoc, mul_assoc, hc3, mul_assoc, hc4,
            one_smul, one_smul]
    · let alp : Fˣ := alp_inv⁻¹
      let bet : Fˣ := bet_inv⁻¹
      have halp : alp • v₂'' = v₁ := by
        rw [← halp_inv, inv_smul_smul]
      have hbet : bet • v₁'' = v₂ := by
        rw [← hbet_inv, inv_smul_smul]
      have halp_bet : alp * bet = 1 := by
        apply Units.ext
        rw [Units.val_mul, Units.val_one]
        apply (algebraMap F K).injective
        apply mul_right_cancel₀ (mul_ne_zero hv₁''0 hv₂''0)
        calc algebraMap F K ((alp : F) * (bet : F)) * (v₁'' * v₂'')
            = (algebraMap F K bet * v₁'') * (algebraMap F K alp * v₂'') := by
              rw [map_mul]; ring
          _ = v₂ * v₁ := by
              rw [← Algebra.smul_def, ← Algebra.smul_def,
                ← Units.smul_def, ← Units.smul_def, hbet, halp]
          _ = v₁ * v₂ := mul_comm _ _
          _ = v₁'' * v₂'' := hVV''
          _ = algebraMap F K 1 * (v₁'' * v₂'') := by rw [map_one, one_mul]
      have hlin : u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'') =
          u₂'' * (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') := by
        have h1 : u₁ * v₂ = (lam * bet : Fˣ) • (u₁'' * v₁'') := by
          rw [← hlam, ← hbet, Units.smul_def, Units.smul_def, Units.smul_def,
            Units.val_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        have h2 : v₁ * u₂ = (alp * mu : Fˣ) • (u₂'' * v₂'') := by
          rw [← halp, ← hmu, Units.smul_def, Units.smul_def, Units.smul_def,
            Units.val_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        have hUV2 := hUV''
        rw [h1, h2] at hUV2
        calc u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')
            = (lam * bet : Fˣ) • (u₁'' * v₁'') - u₁'' * v₂'' := by
              rw [mul_sub, mul_smul_comm, Units.smul_def]
          _ = v₁'' * u₂'' - (alp * mu : Fˣ) • (u₂'' * v₂'') := by
              linear_combination hUV2
          _ = u₂'' * (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') := by
              rw [mul_sub, mul_comm v₁'' u₂'', mul_smul_comm, Units.smul_def]
      rcases eq_or_ne (((lam * bet : Fˣ) : F) • v₁'' - v₂'') 0 with hv_zero | hv_ne
      · have hv₂''_eq : v₂'' = ((lam * bet : Fˣ) : F) • v₁'' :=
          (sub_eq_zero.mp hv_zero).symm
        left
        refine ⟨⟨lam⁻¹, ?_⟩, ⟨mu⁻¹, ?_⟩⟩
        · rw [smul_add, ← hlam, ← halp, hv₂''_eq, inv_smul_smul]
          congr 1
          rw [Units.smul_def, Units.smul_def, smul_smul, smul_smul]
          have hbet_eq : (bet : F) = (alp : F)⁻¹ := by
            have := congrArg Units.val halp_bet
            simp only [Units.val_mul, Units.val_one] at this
            exact eq_inv_of_mul_eq_one_right this
          have hcoeff : ((lam⁻¹ : Fˣ) : F) * ((alp : F) * ((lam * bet : Fˣ) : F)) = 1 := by
            simp only [Units.val_inv_eq_inv_val, Units.val_mul, hbet_eq]
            have hlam0 : (lam : F) ≠ 0 := lam.ne_zero
            have halp0 : (alp : F) ≠ 0 := alp.ne_zero
            field_simp [hlam0, halp0]
          rw [mul_assoc, hcoeff, one_smul]
        · rw [smul_add, ← hmu, ← hbet, hv₂''_eq]
          congr 1
          · rw [inv_smul_smul]
          · rw [Units.smul_def, Units.smul_def, smul_smul]
            congr 1
            have hmu_eq : (mu : F) = (lam : F)⁻¹ := by
              have := congrArg Units.val hlam_mu
              simp only [Units.val_mul, Units.val_one] at this
              exact eq_inv_of_mul_eq_one_right this
            simp [hmu_eq, Units.val_mul]
      · have hv_ne' : v₁'' - ((alp * mu : Fˣ) : F) • v₂'' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hlin
          rcases mul_eq_zero.mp hlin with h | h
          · exact hu₁''0 h
          · exact hv_ne h
        obtain ⟨⟨gam, hgam⟩, ⟨del, hdel⟩⟩ := hUV_symm u₁'' hu₁'' u₂'' hu₂''
          (((lam * bet : Fˣ) : F) • v₁'' - v₂'')
          (V.sub_mem (V.smul_mem _ hv₁'') hv₂'')
          (v₁'' - ((alp * mu : Fˣ) : F) • v₂'')
          (V.sub_mem hv₁'' (V.smul_mem _ hv₂''))
          hu₁''0 hu₂''0 hv_ne hv_ne' hlin
        have hmu_eq : (mu : F) = (lam : F)⁻¹ := by
          have := congrArg Units.val hlam_mu
          simp only [Units.val_mul, Units.val_one] at this
          exact eq_inv_of_mul_eq_one_right this
        have hbet_eq : (bet : F) = (alp : F)⁻¹ := by
          have := congrArg Units.val halp_bet
          simp only [Units.val_mul, Units.val_one] at this
          exact eq_inv_of_mul_eq_one_right this
        have hmul_eq : (1 : F) • (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) =
            ((gam : F) * (del : F)) • (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := by
          calc (1 : F) • (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂''))
              = u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'') := one_smul _ _
            _ = u₂'' * (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') := hlin
            _ = (gam • u₁'') * (del • (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := by
              rw [hgam, hdel]
            _ = ((gam : F) • u₁'') * ((del : F) • (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := rfl
            _ = ((gam : F) * (del : F)) • (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := by
              simp [Algebra.smul_def]; ring
        have hgd1 : (gam : F) * (del : F) = 1 := by
          apply (algebraMap F K).injective
          apply mul_right_cancel₀ (mul_ne_zero hu₁''0 hv_ne)
          calc algebraMap F K ((gam : F) * (del : F)) *
                  (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂''))
              = ((gam : F) * (del : F)) •
                  (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := (Algebra.smul_def _ _).symm
            _ = (1 : F) • (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) := hmul_eq.symm
            _ = algebraMap F K 1 * (u₁'' * (((lam * bet : Fˣ) : F) • v₁'' - v₂'')) :=
              Algebra.smul_def _ _
        have hlb_am : ((lam * bet : Fˣ) : F) • (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') =
            ((lam * bet : Fˣ) : F) • v₁'' - v₂'' := by
          rw [smul_sub, smul_smul]
          congr 1
          have hcoeff : ((lam * bet : Fˣ) : F) * ((alp * mu : Fˣ) : F) = 1 := by
            simp only [Units.val_mul, hmu_eq, hbet_eq]
            have hlam0 : (lam : F) ≠ 0 := lam.ne_zero
            have halp0 : (alp : F) ≠ 0 := alp.ne_zero
            field_simp [hlam0, halp0]
          rw [hcoeff, one_smul]
        have hdel_lb : (del : F) * ((lam * bet : Fˣ) : F) = 1 := by
          apply (algebraMap F K).injective
          apply mul_right_cancel₀ hv_ne'
          have h1 : (((del : F) * ((lam * bet : Fˣ) : F)) •
              (v₁'' - ((alp * mu : Fˣ) : F) • v₂'')) = v₁'' - ((alp * mu : Fˣ) : F) • v₂'' := by
            rw [mul_smul, hlb_am, ← Units.smul_def, hdel]
          calc algebraMap F K ((del : F) * ((lam * bet : Fˣ) : F)) *
                  (v₁'' - ((alp * mu : Fˣ) : F) • v₂'')
              = (((del : F) * ((lam * bet : Fˣ) : F)) •
                  (v₁'' - ((alp * mu : Fˣ) : F) • v₂'')) := (Algebra.smul_def _ _).symm
            _ = (1 : F) • (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') := by rw [h1, one_smul]
            _ = algebraMap F K 1 * (v₁'' - ((alp * mu : Fˣ) : F) • v₂'') :=
              Algebra.smul_def _ _
        have hgam_eq : (gam : F) = ((lam * bet : Fˣ) : F) := by
          calc (gam : F) = (gam : F) * ((del : F) * ((lam * bet : Fˣ) : F)) := by
                rw [hdel_lb, mul_one]
            _ = ((gam : F) * (del : F)) * ((lam * bet : Fˣ) : F) := by ring
            _ = ((lam * bet : Fˣ) : F) := by rw [hgd1, one_mul]
        right
        refine ⟨⟨alp⁻¹, ?_⟩, ⟨bet⁻¹, ?_⟩⟩
        · rw [← hlam, ← halp, Units.smul_def, Units.smul_def, Units.smul_def,
            smul_add, smul_smul, smul_smul, ← hgam, Units.smul_def, hgam_eq]
          congr 1
          · congr 1
            simp only [Units.val_inv_eq_inv_val, Units.val_mul, hbet_eq]
            have halp0 : (alp : F) ≠ 0 := alp.ne_zero
            field_simp [halp0]
          · simp [Units.val_inv_eq_inv_val]
        · rw [← hmu, ← hbet, Units.smul_def, Units.smul_def, Units.smul_def,
            smul_add, smul_smul, smul_smul, ← hgam, Units.smul_def, hgam_eq]
          congr 1
          · rw [smul_smul]
            have hcoeff : ((bet⁻¹ : Fˣ) : F) * (mu : F) * ((lam * bet : Fˣ) : F) = 1 := by
              simp only [Units.val_inv_eq_inv_val, Units.val_mul, hmu_eq, hbet_eq]
              have hlam0 : (lam : F) ≠ 0 := lam.ne_zero
              have halp0 : (alp : F) ≠ 0 := alp.ne_zero
              field_simp [hlam0, halp0]
            rw [hcoeff, one_smul]
          · simp [Units.val_inv_eq_inv_val]
  rcases hsidon_U u₁ hu₁ u₂ hu₂ u₁' hu₁' u₂' hu₂' hu₁_ne hu₂_ne hu₁'_ne hu₂'_ne hUU with
    ⟨⟨lam_inv, hlam_inv⟩, ⟨mu_inv, hmu_inv⟩⟩ |
    ⟨⟨lam_inv, hlam_inv⟩, ⟨mu_inv, hmu_inv⟩⟩
  · let lam : Fˣ := lam_inv⁻¹
    let mu : Fˣ := mu_inv⁻¹
    have hlam : lam • u₁' = u₁ := by
      rw [← hlam_inv, inv_smul_smul]
    have hmu : mu • u₂' = u₂ := by
      rw [← hmu_inv, inv_smul_smul]
    exact hgeneric hu₁' hv₁' hu₂' hv₂' hu₁'_ne hv₁'_ne hu₂'_ne hv₂'_ne hUU hUV hVV
      ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩
  · let lam : Fˣ := lam_inv⁻¹
    let mu : Fˣ := mu_inv⁻¹
    have hlam : lam • u₂' = u₁ := by
      rw [← hlam_inv, inv_smul_smul]
    have hmu : mu • u₁' = u₂ := by
      rw [← hmu_inv, inv_smul_smul]
    have hsw := hgeneric hu₂' hv₂' hu₁' hv₁' hu₂'_ne hv₂'_ne hu₁'_ne hv₁'_ne
      (by linear_combination hUU)
      (by linear_combination hUV)
      (by linear_combination hVV)
      ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

end Proposition2_6

end Papers.arxiv_2305_13913
