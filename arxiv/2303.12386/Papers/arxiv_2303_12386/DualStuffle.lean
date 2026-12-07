module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.ClassicalMzv
public import Papers.arxiv_2303_12386.GeneralizedQuasiShuffleAssoc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classical Dual Stuffle Product $\shuffle_{Sh}$ and Double Shuffle Decomposition

Formalization of the second part of Section 3.3 (lines 1280–1331) of
Masataka Satoh, *Generalized quasi-shuffle products* (`arXiv:2303.12386v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `shDualDia`, `shDualShuffle`, `shDualShuffleCommRing`, `shDualShuffleAlgebra`,
  `shDualShuffle_mem_satohOne`, `shDualShuffle_mem_satohZero`:
  the product $\diamond_{Sh}$ on $\mathbb{Q}\{x, y\}$ and the dual stuffle product $\shuffle_{Sh}$
  on $\mathfrak{H}$.
- `satohTau_satohStuffle_satohTau`:
  Corollary 3.22 (`main.tex:1297`), proving $\tau(\tau(w) \ast \tau(v)) = w \shuffle_{Sh} v$
  for all $w, v \in \mathfrak{H}^0$.
- `shDualDiff`, `shDualShuffle_eq_satohShuffle_add_shDualDiff`, `shDualDiff_letterSingle_mul`,
  `finiteDoubleShuffle_eq_neg_satohTau_shDualDiff`:
  decomposition $\alpha w \shuffle_{Sh} \beta v = \alpha w \shuffle \beta v + D(\alpha w, \beta v)$
  and Proposition 3.23 (`main.tex:1309`) $\mathrm{ds}(w, v) = -\tau(D(\tau(w), \tau(v)))$.
- `shDualDiff_satohZ_two_two`, `finiteDoubleShuffle_satohZ_two_two`:
  Example 3.24 (`main.tex:1326`) computing $\mathrm{ds}(z_2, z_2) = 4 z_3 z_1 - z_4$.

## Source correspondence

- Dual stuffle $\shuffle_{Sh}$ & Corollary 3.22 (`main.tex:1280-1301`): `shDualDia`,
  `shDualShuffle`, `satohTau_satohStuffle_satohTau`.
- Decomposition $D$ & Proposition 3.23 (`main.tex:1303-1314`): `shDualDiff`,
  `finiteDoubleShuffle_eq_neg_satohTau_shDualDiff`.
- Example 3.24 (`main.tex:1326-1331`): `shDualDiff_satohZ_two_two`,
  `finiteDoubleShuffle_satohZ_two_two`.

## Formalization notes

None in Section 3.3 (lines 1280–1331).
-/

public section

namespace Papers.arxiv_2303_12386

open MultipleZeta
open scoped Papers.arxiv_2303_12386

/-! ### Section 1: Dual Stuffle Product $\shuffle_{Sh}$ and Double Shuffle Decomposition -/

section ClassicalDualStuffle

/-- Letter-pair product $\diamond_{Sh}$ on $\{x, y\}$:
$(x, y), (y, x) \mapsto -xy$, $(y, y) \mapsto -yy$, $(x, x) \mapsto xy$. -/
noncomputable def shDualDiaFun : HoffmanLetter → HoffmanLetter → HoffmanAlgebra
  | .x, .x => wordSingle (FreeMonoid.of .x * FreeMonoid.of .y)
  | .x, .y => -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y)
  | .y, .x => -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y)
  | .y, .y => -wordSingle (FreeMonoid.of .y * FreeMonoid.of .y)

/-- The $\mathbb{Q}$-bilinear product $\diamond_{Sh} : \mathbb{Q}\{x, y\} \times
\mathbb{Q}\{x, y\} \to \mathfrak{H}$. -/
noncomputable def shDualDia :
    (HoffmanLetter →₀ ℚ) →ₗ[ℚ] (HoffmanLetter →₀ ℚ) →ₗ[ℚ] HoffmanAlgebra :=
  mkBilinearDia shDualDiaFun

/-- The generalized quasi-shuffle product $\shuffle_{Sh}$ on $\mathfrak{H}$ associated to
$\diamond_{Sh}$. -/
noncomputable def shDualShuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  genQuasiShuffle shDualDia

lemma shDualDia_def : shDualDia = mkBilinearDia shDualDiaFun := by rfl
lemma shDualShuffle_def : shDualShuffle = genQuasiShuffle shDualDia := by rfl

@[simp] lemma diaSingle_shDualDia_x_x :
    diaSingle shDualDia .x .x = wordSingle (FreeMonoid.of .x * FreeMonoid.of .y) := by
  simp [shDualDia, shDualDiaFun]
@[simp] lemma diaSingle_shDualDia_x_y :
    diaSingle shDualDia .x .y = -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y) := by
  simp [shDualDia, shDualDiaFun]
@[simp] lemma diaSingle_shDualDia_y_x :
    diaSingle shDualDia .y .x = -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y) := by
  simp [shDualDia, shDualDiaFun]
@[simp] lemma diaSingle_shDualDia_y_y :
    diaSingle shDualDia .y .y = -wordSingle (FreeMonoid.of .y * FreeMonoid.of .y) := by
  simp [shDualDia, shDualDiaFun]

@[simp] lemma shDualShuffle_one_left (u : HoffmanAlgebra) : shDualShuffle 1 u = u :=
  genQuasiShuffle_one_left shDualDia u
@[simp] lemma shDualShuffle_one_right (u : HoffmanAlgebra) : shDualShuffle u 1 = u :=
  genQuasiShuffle_one_right shDualDia u

lemma shDualShuffle_letterSingle_mul (α β : HoffmanLetter) (u v : HoffmanAlgebra) :
    shDualShuffle (letterSingle α * u) (letterSingle β * v) =
      letterSingle α * shDualShuffle u (letterSingle β * v) +
        letterSingle β * shDualShuffle (letterSingle α * u) v +
        diaSingle shDualDia α β * shDualShuffle u v :=
  genQuasiShuffle_letterSingle_mul shDualDia α β u v

/-- Commutativity of $\diamond_{Sh}$ on $\{x, y\}$. -/
theorem shDualDia_comm : IsCommDia shDualDia := by
  intro a b; cases a <;> cases b <;> simp

/-- Single-tail factorizability of $\diamond_{Sh}$. -/
theorem shDualDia_factorizable : IsFactorizableDia shDualDia := by
  intro a b; cases a <;> cases b
  · rw [diaSingle_shDualDia_x_x, wordSingle_def]
    exact exists_factor_of_single_pos (1 : ℚ)
      (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y) (by simp)
  · rw [diaSingle_shDualDia_x_y, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ)
      (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y) (by simp)
  · rw [diaSingle_shDualDia_y_x, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ)
      (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y) (by simp)
  · rw [diaSingle_shDualDia_y_y, wordSingle_def, ← MonoidAlgebra.single_neg]
    exact exists_factor_of_single_pos (-1 : ℚ)
      (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of HoffmanLetter.y) (by simp)

private lemma diaLen_shDualDia (a b : HoffmanLetter) :
    diaLen shDualDia shDualDia_factorizable a b = 2 := by
  cases a <;> cases b
  · have h := diaLen_eq_of_single shDualDia_factorizable (one_ne_zero (α := ℚ))
      (by simp : diaSingle shDualDia .x .x =
        MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) 1) (by simp)
    simpa using h
  · have h := diaLen_eq_of_single shDualDia_factorizable (neg_ne_zero.mpr (one_ne_zero (α := ℚ)))
      (by simp [MonoidAlgebra.single_neg] : diaSingle shDualDia .x .y =
        MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) (-1)) (by simp)
    simpa using h
  · have h := diaLen_eq_of_single shDualDia_factorizable (neg_ne_zero.mpr (one_ne_zero (α := ℚ)))
      (by simp [MonoidAlgebra.single_neg] : diaSingle shDualDia .y .x =
        MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) (-1)) (by simp)
    simpa using h
  · have h := diaLen_eq_of_single shDualDia_factorizable (neg_ne_zero.mpr (one_ne_zero (α := ℚ)))
      (by simp [MonoidAlgebra.single_neg] : diaSingle shDualDia .y .y =
        MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of .y) (-1)) (by simp)
    simpa using h

/-- Associativity condition for $\diamond_{Sh}$. -/
theorem shDualDia_assoc : IsAssocDia shDualDia shDualDia_factorizable := by
  let _ : Nonempty HoffmanLetter := ⟨.x⟩
  have htail (a b : HoffmanLetter) :
      tailOp (diaSingle shDualDia a b) = letterSingle HoffmanLetter.y := by
    cases a <;> cases b
    · rw [diaSingle_shDualDia_x_x, wordSingle_def, tailOp_single_of_ne_zero _ one_ne_zero,
        tailWord_of_mul]
    · have h : diaSingle shDualDia .x .y =
          MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
    · have h : diaSingle shDualDia .y .x =
          MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
    · have h : diaSingle shDualDia .y .y =
          MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of .y) (-1) := by
        simp [MonoidAlgebra.single_neg]
      rw [h, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
  have hl1 : LemmaL1Condition shDualDia shDualDia_factorizable := by
    intro a b c k' _ hk1 hklt
    rw [diaLen_shDualDia] at hklt
    have hk' : k' = 1 := by omega
    subst hk'
    rw [iterTailOp_succ_steps, iterTailOp_zero_steps]
    dsimp only
    rw [htail, headLetter_letterSingle, letterSingle_def, headOp_single, headWord_of]
    cases c <;> simp [wordSingle_def, MonoidAlgebra.single_mul_single]
  refine isAssocDia_of_comm shDualDia shDualDia_comm shDualDia_factorizable ?_
    (fun a b c h2 ↦ by
      simpa only [iterTailOp_succ_steps, iterTailOp_zero_steps] using
        hl1 a b c 1 h2 le_rfl (by rw [diaLen_shDualDia]; omega))
  intro a b c
  exact diaSingle_assoc_of_card_le_two (by decide) shDualDia shDualDia_comm shDualDia_factorizable
    a b c ⟨fun hle1 ↦ by have h := hle1 .x .x; rw [diaLen_shDualDia] at h; omega, fun _ ↦ hl1⟩

/-- Commutativity of $\shuffle_{Sh}$ on $\mathfrak{H}$. -/
theorem shDualShuffle_comm (u v : HoffmanAlgebra) : shDualShuffle u v = shDualShuffle v u :=
  genQuasiShuffle_comm shDualDia shDualDia_comm u v

/-- Associativity of $\shuffle_{Sh}$ on $\mathfrak{H}$. -/
theorem shDualShuffle_assoc (u v w : HoffmanAlgebra) :
    shDualShuffle (shDualShuffle u v) w = shDualShuffle u (shDualShuffle v w) :=
  genQuasiShuffle_assoc shDualDia shDualDia_factorizable shDualDia_assoc u v w

/-- Commutative ring structure on $\mathfrak{H}$ equipped with $\shuffle_{Sh}$. -/
@[instance_reducible] noncomputable def shDualShuffleCommRing : CommRing HoffmanAlgebra :=
  genQuasiShuffleCommRing shDualDia shDualDia_comm shDualDia_factorizable shDualDia_assoc

/-- Commutative $\mathbb{Q}$-algebra structure on $\mathfrak{H}$ equipped with $\shuffle_{Sh}$. -/
@[instance_reducible] noncomputable def shDualShuffleAlgebra :
    @Algebra ℚ HoffmanAlgebra _ shDualShuffleCommRing.toSemiring :=
  genQuasiShuffleAlgebra shDualDia shDualDia_comm shDualDia_factorizable shDualDia_assoc

private lemma isSatohZeroWord_of_y_mul :
    ∀ (l : List HoffmanLetter),
      l.getLast? = some HoffmanLetter.y →
      ∃ (m : ℕ) (w' : HoffmanWord), IsSatohZeroWord w' ∧
        FreeMonoid.ofList l = FreeMonoid.of HoffmanLetter.y ^ m * w'
  | [], h => by simp at h
  | .x :: xs, h =>
    ⟨0, FreeMonoid.ofList (.x :: xs),
      Or.inr ⟨by simp, by simpa using h⟩,
      by simp⟩
  | .y :: xs, h => by
    cases xs with
    | nil =>
      refine ⟨1, 1, isSatohZeroWord_one, ?_⟩
      ext; simp
    | cons c cs =>
      have hlast : (c :: cs).getLast? = some HoffmanLetter.y := by
        simpa [List.getLast?_cons_cons] using h
      obtain ⟨m, w', hw', heq⟩ := isSatohZeroWord_of_y_mul (c :: cs) hlast
      refine ⟨m + 1, w', hw', ?_⟩
      have hcons : FreeMonoid.ofList (.y :: c :: cs) =
          FreeMonoid.of HoffmanLetter.y * FreeMonoid.ofList (c :: cs) := by
        ext; simp
      rw [hcons, heq, pow_succ', mul_assoc]

private lemma isSatohZeroWord_decompose {w : HoffmanWord} (hw : IsSatohZeroWord w) :
    w = 1 ∨ ∃ (m : ℕ) (w' : HoffmanWord), IsSatohZeroWord w' ∧
      w = FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y ^ m * w' := by
  rcases hw with rfl | ⟨hx, hy⟩
  · exact Or.inl rfl
  · right
    cases hl : w.toList with
    | nil => simp [hl] at hx
    | cons c cs =>
      have hc : c = .x := by simpa [hl] using hx
      subst hc
      cases cs with
      | nil => simp [hl] at hy
      | cons d ds =>
        have hlast : (d :: ds).getLast? = some HoffmanLetter.y := by
          rw [hl] at hy; simpa [List.getLast?_cons_cons] using hy
        obtain ⟨m, w', hw', heq⟩ := isSatohZeroWord_of_y_mul (d :: ds) hlast
        refine ⟨m, w', hw', ?_⟩
        have hw_eq : w = FreeMonoid.of HoffmanLetter.x * FreeMonoid.ofList (d :: ds) := by
          ext; simp [hl]
        rw [hw_eq, heq, mul_assoc]

private lemma neg_mul_hoffmanAlg (x y : HoffmanAlgebra) : (-x) * y = -(x * y) := by
  have h1 : (-x) * y + x * y = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  exact eq_neg_of_add_eq_zero_left h1

private lemma shDualShuffle_y_mul_left_list :
    ∀ (l : List HoffmanLetter), l ≠ [] → ∀ (u : HoffmanAlgebra),
      shDualShuffle (satohY * u) (wordSingle (FreeMonoid.ofList l)) =
        satohY * shDualShuffle u (wordSingle (FreeMonoid.ofList l))
  | [], h, _ => absurd rfl h
  | c :: cs, _, u => by
    let z' := FreeMonoid.ofList cs
    have hz_eq : wordSingle (R := ℚ) (FreeMonoid.ofList (c :: cs)) =
        letterSingle c * wordSingle z' := by
      have h1 : FreeMonoid.ofList (c :: cs) = FreeMonoid.of c * z' := by ext; simp [z']
      rw [h1, letterSingle_def, wordSingle_def, wordSingle_def,
        MonoidAlgebra.single_mul_single, one_mul]
    have hy : satohY = letterSingle (R := ℚ) HoffmanLetter.y := by
      rw [satohY_def, hoffmanY_def]
    rw [hz_eq]
    cases cs with
    | nil =>
      have hz'1 : (wordSingle z' : HoffmanAlgebra) = 1 := rfl
      rw [hz'1, hy, shDualShuffle_letterSingle_mul .y c u 1,
        shDualShuffle_one_right, shDualShuffle_one_right, mul_one, ← hy]
      cases c
      · have hxy : wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y) =
            letterSingle HoffmanLetter.x * satohY := by
          rw [hy, letterSingle_def, letterSingle_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [diaSingle_shDualDia_y_x, hxy, neg_mul_hoffmanAlg, mul_assoc]
        abel
      · have hyy : wordSingle (R := ℚ) (FreeMonoid.of .y * FreeMonoid.of .y) =
            letterSingle HoffmanLetter.y * satohY := by
          rw [hy, letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
        rw [diaSingle_shDualDia_y_y, hyy, neg_mul_hoffmanAlg, mul_assoc]
        abel
    | cons d ds =>
      have ih := shDualShuffle_y_mul_left_list (d :: ds) (by simp) u
      rw [hy, shDualShuffle_letterSingle_mul .y c u (wordSingle z'), ← hy, ih]
      cases c
      · have hxy : wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y) =
            letterSingle HoffmanLetter.x * satohY := by
          rw [hy, letterSingle_def, letterSingle_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [diaSingle_shDualDia_y_x, hxy, neg_mul_hoffmanAlg, mul_assoc]
        abel
      · have hyy : wordSingle (R := ℚ) (FreeMonoid.of .y * FreeMonoid.of .y) =
            letterSingle HoffmanLetter.y * satohY := by
          rw [hy, letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
        rw [diaSingle_shDualDia_y_y, hyy, neg_mul_hoffmanAlg, mul_assoc]
        abel

private lemma shDualShuffle_y_pow_left_of_isSatohZeroWord (m : ℕ) (u : HoffmanAlgebra)
    {z : HoffmanWord} (hz : IsSatohZeroWord z) :
    shDualShuffle (satohY ^ m * u) (wordSingle z) =
      satohY ^ m * shDualShuffle u (wordSingle z) := by
  rcases hz with rfl | ⟨hx, _⟩
  · have hw1 : (wordSingle (1 : HoffmanWord) : HoffmanAlgebra) = 1 := rfl
    rw [hw1, shDualShuffle_one_right, shDualShuffle_one_right]
  · have hzl_ne : z.toList ≠ [] := by intro h; rw [h] at hx; simp at hx
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← FreeMonoid.ofList_toList z,
        shDualShuffle_y_mul_left_list z.toList hzl_ne (satohY ^ k * u),
        FreeMonoid.ofList_toList, ih, ← mul_assoc]

private lemma shDualShuffle_y_pow_both :
    ∀ (s m n : ℕ) (w' v' : HoffmanWord), m + n ≤ s → IsSatohZeroWord w' → IsSatohZeroWord v' →
      shDualShuffle (satohY ^ m * wordSingle w') (satohY ^ n * wordSingle v') =
        satohY ^ (m + n) * shDualShuffle (wordSingle w') (wordSingle v')
  | 0, m, n, w', v', hs, _, _ => by
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn; simp
  | s + 1, 0, n, w', v', _, hw', _ => by
    rw [pow_zero, one_mul, zero_add, shDualShuffle_comm]
    rw [shDualShuffle_y_pow_left_of_isSatohZeroWord n _ hw', shDualShuffle_comm]
  | s + 1, m + 1, 0, w', v', _, _, hv' => by
    rw [pow_zero, one_mul, add_zero]
    exact shDualShuffle_y_pow_left_of_isSatohZeroWord (m + 1) _ hv'
  | s + 1, m + 1, n + 1, w', v', hs, hw', hv' => by
    have hy : satohY = letterSingle (R := ℚ) HoffmanLetter.y := by
      rw [satohY_def, hoffmanY_def]
    have hyy : wordSingle (R := ℚ) (FreeMonoid.of .y * FreeMonoid.of .y) =
        satohY * satohY := by
      rw [hy, letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    have hym : satohY ^ (m + 1) * wordSingle w' =
        letterSingle HoffmanLetter.y * (satohY ^ m * wordSingle w') := by
      rw [pow_succ', mul_assoc, ← hy]
    have hyn : satohY ^ (n + 1) * wordSingle v' =
        letterSingle HoffmanLetter.y * (satohY ^ n * wordSingle v') := by
      rw [pow_succ', mul_assoc, ← hy]
    rw [hym, hyn,
      shDualShuffle_letterSingle_mul .y .y
        (satohY ^ m * wordSingle w') (satohY ^ n * wordSingle v'),
      ← hy, diaSingle_shDualDia_y_y, hyy, ← mul_assoc satohY (satohY ^ n),
      ← mul_assoc satohY (satohY ^ m), ← pow_succ' satohY n, ← pow_succ' satohY m,
      shDualShuffle_y_pow_both s m (n + 1) w' v' (by omega) hw' hv',
      shDualShuffle_y_pow_both s (m + 1) n w' v' (by omega) hw' hv',
      shDualShuffle_y_pow_both s m n w' v' (by omega) hw' hv']
    have h1 : m + (n + 1) + 1 = m + 1 + (n + 1) := by omega
    have h2 : m + 1 + n + 1 = m + 1 + (n + 1) := by omega
    have h3 : m + n + 2 = m + 1 + (n + 1) := by omega
    have hp1 : satohY * (satohY ^ (m + (n + 1)) *
          shDualShuffle (wordSingle w') (wordSingle v')) =
        satohY ^ (m + 1 + (n + 1)) * shDualShuffle (wordSingle w') (wordSingle v') := by
      rw [← mul_assoc, ← pow_succ', h1]
    have hp2 : satohY * (satohY ^ (m + 1 + n) *
          shDualShuffle (wordSingle w') (wordSingle v')) =
        satohY ^ (m + 1 + (n + 1)) * shDualShuffle (wordSingle w') (wordSingle v') := by
      rw [← mul_assoc, ← pow_succ', h2]
    have hp3 : -(satohY * satohY) * (satohY ^ (m + n) *
          shDualShuffle (wordSingle w') (wordSingle v')) =
        -(satohY ^ (m + 1 + (n + 1)) * shDualShuffle (wordSingle w') (wordSingle v')) := by
      have hy2 : satohY * satohY * satohY ^ (m + n) = satohY ^ (m + 1 + (n + 1)) := by
        rw [← pow_two, ← pow_add, add_comm 2 (m + n), h3]
      rw [neg_mul_hoffmanAlg, ← mul_assoc, hy2]
    rw [hp1, hp2, hp3]
    abel

private lemma satohTau_satohY_pow (m : ℕ) : satohTau (satohY ^ m) = satohX ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', satohTau_mul, satohTau_satohY, ih, ← pow_succ]

private lemma satohTau_x_y_pow (m : ℕ) (w' : HoffmanAlgebra) :
    satohTau (satohX * satohY ^ m * w') = satohTau w' * satohZ (m + 1) := by
  rw [satohTau_mul, satohTau_mul, satohTau_satohX, satohTau_satohY_pow, satohZ_def,
    Nat.add_sub_cancel]

private lemma hsmul_bilin_rat {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [AddCommMonoid M₃] [Module ℚ M₁] [Module ℚ M₂] [Module ℚ M₃]
    (B : M₁ →ₗ[ℚ] M₂ →ₗ[ℚ] M₃) (r s : ℚ) (x0 : M₁) (y0 : M₂) :
    B (r • x0) (s • y0) = (r * s) • B x0 y0 := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_comm, smul_smul]

private lemma satohStuffle_right_satohZ {u v : HoffmanAlgebra}
    (hu : u ∈ SatohOne) (hv : v ∈ SatohOne) (m n : ℕ) :
    satohStuffle (u * satohZ (m + 1)) (v * satohZ (n + 1)) =
      satohStuffle u (v * satohZ (n + 1)) * satohZ (m + 1) +
        satohStuffle (u * satohZ (m + 1)) v * satohZ (n + 1) +
        satohStuffle u v * satohZ (m + n + 2) := by
  let i : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hij : (i + j).val = m + n + 2 := by change (m + 1) + (n + 1) = m + n + 2; omega
  change satohStuffle (u * satohZ i.val) (v * satohZ j.val) =
    satohStuffle u (v * satohZ j.val) * satohZ i.val +
      satohStuffle (u * satohZ i.val) v * satohZ j.val +
      satohStuffle u v * satohZ (m + n + 2)
  rw [← hij]
  have hrev (u0 : HoffmanAlgebra) (k : ℕ+) :
      algRev (u0 * satohZ k.val) = hoffmanZ k.val * algRev u0 := by
    rw [algRev_mul, algRev_satohZ]
  apply (Function.Involutive.injective algRev_involutive)
  simp only [algRev_satohStuffle, map_add, hrev]
  have hA : algRev u ∈ HoffmanOne := algRev_mem_hoffmanOne_iff.mpr hu
  have hB : algRev v ∈ HoffmanOne := algRev_mem_hoffmanOne_iff.mpr hv
  have hcons (k : ℕ+) (ks : List ℕ+) :
      hoffmanZ k.val * MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 1 =
        MonoidAlgebra.single (hoffmanPosIndexEquiv (k :: ks)).1 1 := by
    rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
      hoffmanPosIndexEquiv_apply, hoffmanPosIndexEquiv_apply, List.map_cons,
      hoffmanWordOfIndex_cons, mul_assoc]
  have hsum_cons (k : ℕ+) (L : List (List ℕ+)) :
      hoffmanZ k.val *
          ((L.map fun ks ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 (1 : ℚ)).sum) =
        ((L.map (k :: ·)).map fun ks ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons ks rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons, mul_add,
        hcons, ih]
  have hterm (a b : HoffmanWord) (ha1 : IsHoffmanOneWord a) (hb1 : IsHoffmanOneWord b)
      (ca cb : ℚ) :
      hoffmanStuffle (hoffmanZ i.val * MonoidAlgebra.single a ca)
          (hoffmanZ j.val * MonoidAlgebra.single b cb) =
        hoffmanZ i.val * hoffmanStuffle (MonoidAlgebra.single a ca)
            (hoffmanZ j.val * MonoidAlgebra.single b cb) +
          hoffmanZ j.val * hoffmanStuffle (hoffmanZ i.val * MonoidAlgebra.single a ca)
            (MonoidAlgebra.single b cb) +
          hoffmanZ (i + j).val * hoffmanStuffle (MonoidAlgebra.single a ca)
            (MonoidAlgebra.single b cb) := by
    have ha : MonoidAlgebra.single a ca = ca • MonoidAlgebra.single a 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    have hb : MonoidAlgebra.single b cb = cb • MonoidAlgebra.single b 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [ha, hb, mul_smul_comm, mul_smul_comm,
      hsmul_bilin_rat hoffmanStuffle, hsmul_bilin_rat hoffmanStuffle,
      hsmul_bilin_rat hoffmanStuffle, hsmul_bilin_rat hoffmanStuffle,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add]
    congr 1
    let as := hoffmanPosIndexEquiv.symm ⟨a, ha1⟩
    let bs := hoffmanPosIndexEquiv.symm ⟨b, hb1⟩
    have ha_eq : a = (hoffmanPosIndexEquiv as).1 :=
      (congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨a, ha1⟩)).symm
    have hb_eq : b = (hoffmanPosIndexEquiv bs).1 :=
      (congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨b, hb1⟩)).symm
    rw [ha_eq, hb_eq, hcons i as, hcons j bs, hoffmanStuffle_posIndex_single,
      indexStuffle_cons_cons, List.map_append, List.map_append, List.sum_append, List.sum_append,
      ← hsum_cons i, ← hsum_cons j, ← hsum_cons (i + j),
      ← hoffmanStuffle_posIndex_single, ← hoffmanStuffle_posIndex_single,
      ← hoffmanStuffle_posIndex_single]
  have hleft (a : HoffmanWord) (ha1 : IsHoffmanOneWord a) (ca : ℚ) :
      hoffmanStuffle (hoffmanZ i.val * MonoidAlgebra.single a ca) (hoffmanZ j.val * algRev v) =
        hoffmanZ i.val * hoffmanStuffle (MonoidAlgebra.single a ca) (hoffmanZ j.val * algRev v) +
          hoffmanZ j.val * hoffmanStuffle (hoffmanZ i.val * MonoidAlgebra.single a ca) (algRev v) +
          hoffmanZ (i + j).val * hoffmanStuffle (MonoidAlgebra.single a ca) (algRev v) := by
    rw [← MonoidAlgebra.sum_coeff_single (algRev v)]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb_mem ↦
      hterm a b ha1 (mem_hoffmanOne_iff.mp hB b (Finsupp.mem_support_iff.mp hb_mem))
        ca ((algRev v).coeff b)
  rw [← MonoidAlgebra.sum_coeff_single (algRev u)]
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha_mem ↦
    hleft a (mem_hoffmanOne_iff.mp hA a (Finsupp.mem_support_iff.mp ha_mem))
      ((algRev u).coeff a)

private theorem satohTau_satohStuffle_word_aux :
    ∀ (t : ℕ) (w v : HoffmanWord),
      w.toList.length + v.toList.length ≤ t →
      IsSatohZeroWord w → IsSatohZeroWord v →
      satohTau (satohStuffle (satohTau (wordSingle w)) (satohTau (wordSingle v))) =
        shDualShuffle (wordSingle w) (wordSingle v)
  | 0, w, v, ht, _, _ => by
    have hw : w = 1 := by
      ext
      have hlen : w.toList.length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero hlen]
    have hv : v = 1 := by
      ext
      have hlen : v.toList.length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero hlen]
    subst hw; subst hv
    have hw1 : (wordSingle (1 : HoffmanWord) : HoffmanAlgebra) = 1 := rfl
    rw [hw1, satohTau_one, satohStuffle_one_left one_mem_satohOne, satohTau_one,
      shDualShuffle_one_left]
  | t + 1, w, v, ht, hw, hv => by
    have hw1 : (wordSingle (1 : HoffmanWord) : HoffmanAlgebra) = 1 := rfl
    rcases isSatohZeroWord_decompose hw with rfl | ⟨m, w', hw', rfl⟩
    · have htv : satohTau (wordSingle (R := ℚ) v) ∈ SatohOne :=
        satohZero_le_satohOne (satohTau_mem_satohZero (single_mem_satohZero hv 1))
      rw [hw1, satohTau_one, satohStuffle_one_left htv, satohTau_involutive,
        shDualShuffle_one_left]
    · rcases isSatohZeroWord_decompose hv with rfl | ⟨n, v', hv', rfl⟩
      · have htw : satohTau (wordSingle (R := ℚ)
            (FreeMonoid.of .x * FreeMonoid.of .y ^ m * w')) ∈ SatohOne :=
          satohZero_le_satohOne (satohTau_mem_satohZero (single_mem_satohZero hw 1))
        rw [hw1, satohTau_one, satohStuffle_one_right htw, satohTau_involutive,
          shDualShuffle_one_right]
      · have hw_alg : wordSingle (R := ℚ)
            (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y ^ m * w') =
            satohX * satohY ^ m * wordSingle w' := by
          rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, wordSingle_def, wordSingle_def,
            MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, one_mul]
        have hv_alg : wordSingle (R := ℚ)
            (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y ^ n * v') =
            satohX * satohY ^ n * wordSingle v' := by
          rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, wordSingle_def, wordSingle_def,
            MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, one_mul]
        have hlen_w : w'.toList.length + 1 ≤
            (FreeMonoid.of HoffmanLetter.x *
              FreeMonoid.of HoffmanLetter.y ^ m * w').toList.length := by
          simp [FreeMonoid.toList_mul]
        have hlen_v : v'.toList.length + 1 ≤
            (FreeMonoid.of HoffmanLetter.x *
              FreeMonoid.of HoffmanLetter.y ^ n * v').toList.length := by
          simp [FreeMonoid.toList_mul]
        have ih1 := satohTau_satohStuffle_word_aux t w'
          (FreeMonoid.of .x * FreeMonoid.of .y ^ n * v') (by omega) hw' hv
        have ih2 := satohTau_satohStuffle_word_aux t
          (FreeMonoid.of .x * FreeMonoid.of .y ^ m * w') v' (by omega) hw hv'
        have ih3 := satohTau_satohStuffle_word_aux t w' v' (by omega) hw' hv'
        have htw' : satohTau (wordSingle (R := ℚ) w') ∈ SatohOne :=
          satohZero_le_satohOne (satohTau_mem_satohZero (single_mem_satohZero hw' 1))
        have htv' : satohTau (wordSingle (R := ℚ) v') ∈ SatohOne :=
          satohZero_le_satohOne (satohTau_mem_satohZero (single_mem_satohZero hv' 1))
        rw [hw_alg, hv_alg, satohTau_x_y_pow, satohTau_x_y_pow,
          satohStuffle_right_satohZ htw' htv' m n,
          map_add, map_add, satohTau_mul, satohTau_mul, satohTau_mul,
          ← satohTau_x_y_pow n (wordSingle v'), ← satohTau_x_y_pow m (wordSingle w'),
          ← hw_alg, ← hv_alg, ih1, ih2, ih3]
        have htau_z : ∀ k : ℕ, satohTau (satohZ (k + 1)) = satohX * satohY ^ k := fun k ↦ by
          have h := congrArg satohTau (satohTau_x_y_pow k 1)
          rw [satohTau_involutive, mul_one, satohTau_one, one_mul] at h
          exact h.symm
        rw [htau_z m, htau_z n, htau_z (m + n + 1)]
        have hx_eq : satohX = letterSingle (R := ℚ) HoffmanLetter.x := by
          rw [satohX_def, hoffmanX_def]
        have hwx_let : wordSingle (R := ℚ)
            (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y ^ m * w') =
            letterSingle HoffmanLetter.x * (satohY ^ m * wordSingle w') := by
          rw [hw_alg, mul_assoc, ← hx_eq]
        have hvx_let : wordSingle (R := ℚ)
            (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y ^ n * v') =
            letterSingle HoffmanLetter.x * (satohY ^ n * wordSingle v') := by
          rw [hv_alg, mul_assoc, ← hx_eq]
        rw [hwx_let, hvx_let, shDualShuffle_letterSingle_mul .x .x,
          diaSingle_shDualDia_x_x, ← hx_eq,
          ← mul_assoc satohX (satohY ^ m), ← mul_assoc satohX (satohY ^ n),
          ← hw_alg, ← hv_alg,
          shDualShuffle_y_pow_left_of_isSatohZeroWord m _ hv,
          shDualShuffle_comm _ (satohY ^ n * wordSingle v'),
          shDualShuffle_y_pow_left_of_isSatohZeroWord n _ hw,
          shDualShuffle_comm (wordSingle v'),
          shDualShuffle_y_pow_both (m + n) m n w' v' le_rfl hw' hv']
        have hxy_eq : wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y) =
            satohX * satohY := by
          rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, wordSingle_def,
            MonoidAlgebra.single_mul_single, one_mul]
        rw [hxy_eq]
        simp only [← mul_assoc, pow_succ']

/-- Classical dual stuffle relation: for all $w, v \in \mathfrak{H}^0$,
$\tau(\tau(w) \ast \tau(v)) = w \shuffle_{Sh} v$. -/
theorem satohTau_satohStuffle_satohTau {w v : HoffmanAlgebra}
    (hw : w ∈ SatohZero) (hv : v ∈ SatohZero) :
    satohTau (satohStuffle (satohTau w) (satohTau v)) = shDualShuffle w v := by
  have hsingle (u₁ u₂ : HoffmanWord) (hu₁ : IsSatohZeroWord u₁) (hu₂ : IsSatohZeroWord u₂)
      (c d : ℚ) :
      satohTau (satohStuffle (satohTau (MonoidAlgebra.single u₁ c))
        (satohTau (MonoidAlgebra.single u₂ d))) =
        shDualShuffle (MonoidAlgebra.single u₁ c) (MonoidAlgebra.single u₂ d) := by
    have hc : MonoidAlgebra.single u₁ c = c • wordSingle u₁ := by
      rw [wordSingle_def, MonoidAlgebra.smul_single', mul_one]
    have hd : MonoidAlgebra.single u₂ d = d • wordSingle u₂ := by
      rw [wordSingle_def, MonoidAlgebra.smul_single', mul_one]
    rw [hc, hd, satohTau.map_smul, satohTau.map_smul,
      hsmul_bilin_rat satohStuffle, hsmul_bilin_rat shDualShuffle, satohTau.map_smul,
      satohTau_satohStuffle_word_aux _ u₁ u₂ le_rfl hu₁ hu₂]
  have hleft (u₁ : HoffmanWord) (hu₁ : IsSatohZeroWord u₁) (c : ℚ) :
      satohTau (satohStuffle (satohTau (MonoidAlgebra.single u₁ c)) (satohTau v)) =
        shDualShuffle (MonoidAlgebra.single u₁ c) v := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun u₂ hu₂ ↦
      hsingle u₁ u₂ hu₁
        (mem_satohZero_iff.mp hv u₂ (Finsupp.mem_support_iff.mp hu₂)) c (v.coeff u₂)
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u₁ hu₁ ↦
    hleft u₁ (mem_satohZero_iff.mp hw u₁ (Finsupp.mem_support_iff.mp hu₁)) (w.coeff u₁)

private lemma isSatohOneWord_tail {α : HoffmanLetter} {w' : HoffmanWord}
    (hw : IsSatohOneWord (FreeMonoid.of α * w')) : IsSatohOneWord w' := by
  by_cases hw' : w' = 1
  · exact Or.inl hw'
  · right
    have hne : w'.toList ≠ [] := by intro h; apply hw'; ext; simp [h]
    rcases hw with h1 | hlast
    · exfalso; have := congrArg FreeMonoid.toList h1; simp at this
    · simpa [FreeMonoid.toList_mul, List.getLast?_cons_of_ne_nil hne] using hlast

private lemma mul_mem_satohOne_of_right {u f : HoffmanAlgebra} (hf : f ∈ SatohOne)
    (hf1 : f.coeff 1 = 0) : u * f ∈ SatohOne := by
  have hsingle (p : HoffmanWord) (c : ℚ) : MonoidAlgebra.single p c * f ∈ SatohOne := by
    rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun z hzf ↦ ?_
    have hz0 : f.coeff z ≠ 0 := Finsupp.mem_support_iff.mp hzf
    have hz1 : IsSatohOneWord z := mem_satohOne_iff.mp hf z hz0
    have hzne : z ≠ 1 := fun h ↦ by subst h; exact hz0 hf1
    have hzl : z.toList ≠ [] := by intro h; apply hzne; ext; simp [h]
    rw [MonoidAlgebra.single_mul_single]
    refine single_mem_satohOne (Or.inr ?_) _
    rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hzl]
    exact hz1.resolve_left hzne
  rw [← MonoidAlgebra.sum_coeff_single u, Finsupp.sum, Finset.sum_mul]
  exact Submodule.sum_mem _ fun p _ ↦ hsingle p (u.coeff p)

private lemma shDualShuffleWord_mem_satohOne_and_coeff_one :
    ∀ (n : ℕ) (w u : HoffmanWord),
      w.toList.length + u.toList.length ≤ n →
      IsSatohOneWord w → IsSatohOneWord u → (w ≠ 1 ∨ u ≠ 1) →
      genQuasiShuffleWord shDualDia w u ∈ SatohOne ∧
        (genQuasiShuffleWord shDualDia w u).coeff 1 = 0
  | 0, w, u, hn, _, _, hne => by
    exfalso
    rcases hne with hw | hu
    · have hw_len : w.toList.length = 0 := by omega
      exact hw (by ext; simp [List.eq_nil_of_length_eq_zero hw_len])
    · have hu_len : u.toList.length = 0 := by omega
      exact hu (by ext; simp [List.eq_nil_of_length_eq_zero hu_len])
  | n + 1, w, u, hn, hw1, hu1, hne => by
    cases hw : w.toList with
    | nil =>
      have hw_eq : w = 1 := by ext; simp [hw]
      subst hw_eq
      have hu_ne : u ≠ 1 := hne.resolve_left (not_not.mpr rfl)
      rw [genQuasiShuffleWord_one_left]
      exact ⟨single_mem_satohOne hu1 1, by simp [MonoidAlgebra.coeff_single, hu_ne.symm]⟩
    | cons α xs =>
      cases hu : u.toList with
      | nil =>
        have hu_eq : u = 1 := by ext; simp [hu]
        subst hu_eq
        have hw_ne : w ≠ 1 := fun h1 ↦ by simp [h1] at hw
        rw [genQuasiShuffleWord_one_right]
        exact ⟨single_mem_satohOne hw1 1, by simp [MonoidAlgebra.coeff_single, hw_ne.symm]⟩
      | cons β ys =>
        let w' := FreeMonoid.ofList xs
        let u' := FreeMonoid.ofList ys
        have hw_eq : w = FreeMonoid.of α * w' := by ext; simp [hw, w']
        have hu_eq : u = FreeMonoid.of β * u' := by ext; simp [hu, u']
        have hw'1 : IsSatohOneWord w' := isSatohOneWord_tail (hw_eq ▸ hw1)
        have hu'1 : IsSatohOneWord u' := isSatohOneWord_tail (hu_eq ▸ hu1)
        have hu_ne : FreeMonoid.of β * u' ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        have hw_ne : FreeMonoid.of α * w' ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        obtain ⟨hm1, hc1⟩ := shDualShuffleWord_mem_satohOne_and_coeff_one n w'
          (FreeMonoid.of β * u') (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1
          (hu_eq ▸ hu1) (Or.inr hu_ne)
        obtain ⟨hm2, hc2⟩ := shDualShuffleWord_mem_satohOne_and_coeff_one n
          (FreeMonoid.of α * w') u' (by simp [hw, hu, w', u'] at hn ⊢; omega)
          (hw_eq ▸ hw1) hu'1 (Or.inl hw_ne)
        have hcoeff_mul_zero : ∀ (p : HoffmanWord) (hp : p ≠ 1) (c : ℚ) (f : HoffmanAlgebra),
            (MonoidAlgebra.single p c * f).coeff 1 = 0 := by
          intro p hp c f
          rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum]
          have hsum_c : ∀ s : Finset HoffmanWord,
              (∑ i ∈ s, MonoidAlgebra.single p c * MonoidAlgebra.single i (f.coeff i)).coeff 1 =
                ∑ i ∈ s, (MonoidAlgebra.single p c *
                  MonoidAlgebra.single i (f.coeff i)).coeff 1 := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a0 s ha0 ih =>
              rw [Finset.sum_insert ha0, Finset.sum_insert ha0, MonoidAlgebra.coeff_add,
                Finsupp.add_apply, ih]
          rw [hsum_c]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hpz : p * z ≠ 1 := fun h1 ↦ hp (by
            have hpl : p.toList ≠ [] := by intro h; apply hp; ext; simp [h]
            have := congrArg FreeMonoid.toList h1
            simp [FreeMonoid.toList_mul, hpl] at this)
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
          exact Finsupp.single_eq_of_ne hpz.symm
        have hd3 : diaSingle shDualDia α β * genQuasiShuffleWord shDualDia w' u' ∈ SatohOne ∧
            (diaSingle shDualDia α β * genQuasiShuffleWord shDualDia w' u').coeff 1 = 0 := by
          have hdia_mem_c0 : diaSingle shDualDia α β ∈ SatohOne ∧
              (diaSingle shDualDia α β).coeff 1 = 0 := by
            have hxy1 : IsSatohOneWord (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) :=
              Or.inr (by simp)
            have hyy1 : IsSatohOneWord (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of .y) :=
              Or.inr (by simp)
            have hxy_ne : (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) ≠ 1 := fun h1 ↦ by
              have := congrArg FreeMonoid.toList h1; simp at this
            have hyy_ne : (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of .y) ≠ 1 := fun h1 ↦ by
              have := congrArg FreeMonoid.toList h1; simp at this
            cases α <;> cases β
            · rw [diaSingle_shDualDia_x_x]
              exact ⟨single_mem_satohOne hxy1 1, by
                rw [wordSingle_def, MonoidAlgebra.coeff_single]
                exact Finsupp.single_eq_of_ne hxy_ne.symm⟩
            · rw [diaSingle_shDualDia_x_y, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact ⟨single_mem_satohOne hxy1 (-1),
                by rw [MonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hxy_ne.symm⟩
            · rw [diaSingle_shDualDia_y_x, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact ⟨single_mem_satohOne hxy1 (-1),
                by rw [MonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hxy_ne.symm⟩
            · rw [diaSingle_shDualDia_y_y, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact ⟨single_mem_satohOne hyy1 (-1),
                by rw [MonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hyy_ne.symm⟩
          by_cases hne' : w' ≠ 1 ∨ u' ≠ 1
          · obtain ⟨hm3, hc3⟩ := shDualShuffleWord_mem_satohOne_and_coeff_one n w' u'
              (by simp [hw, hu, w', u'] at hn ⊢; omega) hw'1 hu'1 hne'
            refine ⟨mul_mem_satohOne_of_right hm3 hc3, ?_⟩
            have hxy_ne : (FreeMonoid.of HoffmanLetter.x * FreeMonoid.of .y) ≠ 1 := fun h1 ↦ by
              have := congrArg FreeMonoid.toList h1; simp at this
            have hyy_ne : (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of .y) ≠ 1 := fun h1 ↦ by
              have := congrArg FreeMonoid.toList h1; simp at this
            cases α <;> cases β
            · rw [diaSingle_shDualDia_x_x, wordSingle_def]
              exact hcoeff_mul_zero _ hxy_ne 1 _
            · rw [diaSingle_shDualDia_x_y, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact hcoeff_mul_zero _ hxy_ne (-1) _
            · rw [diaSingle_shDualDia_y_x, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact hcoeff_mul_zero _ hxy_ne (-1) _
            · rw [diaSingle_shDualDia_y_y, wordSingle_def, ← MonoidAlgebra.single_neg]
              exact hcoeff_mul_zero _ hyy_ne (-1) _
          · push Not at hne'
            rcases hne' with ⟨hw'1_eq, hu'1_eq⟩
            rw [hw'1_eq, hu'1_eq, genQuasiShuffleWord_one_left, wordSingle_def,
              ← MonoidAlgebra.one_def, mul_one]
            exact hdia_mem_c0
        rw [hw_eq, hu_eq, genQuasiShuffleWord_of_mul]
        have hα_ne : FreeMonoid.of α ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        have hβ_ne : FreeMonoid.of β ≠ 1 := fun h1 ↦ by
          have := congrArg FreeMonoid.toList h1; simp at this
        refine ⟨Submodule.add_mem _
          (Submodule.add_mem _ (mul_mem_satohOne_of_right hm1 hc1)
            (mul_mem_satohOne_of_right hm2 hc2)) hd3.1, ?_⟩
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, letterSingle_def, letterSingle_def,
          hcoeff_mul_zero _ hα_ne 1 _, hcoeff_mul_zero _ hβ_ne 1 _, hd3.2, add_zero, add_zero]

/-- Closure of $\mathfrak{H}^1$ under $\shuffle_{Sh}$. -/
theorem shDualShuffle_mem_satohOne {w v : HoffmanAlgebra}
    (hw : w ∈ SatohOne) (hv : v ∈ SatohOne) : shDualShuffle w v ∈ SatohOne := by
  have hleft (u₁ : HoffmanWord) (h1 : IsSatohOneWord u₁) (c : ℚ) :
      shDualShuffle (MonoidAlgebra.single u₁ c) v ∈ SatohOne := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun u₂ hu₂ ↦ ?_
    have h2 : IsSatohOneWord u₂ := mem_satohOne_iff.mp hv u₂ (Finsupp.mem_support_iff.mp hu₂)
    rw [shDualShuffle_def, genQuasiShuffle_single_single]
    refine Submodule.smul_mem _ _ ?_
    by_cases hne : u₁ ≠ 1 ∨ u₂ ≠ 1
    · exact (shDualShuffleWord_mem_satohOne_and_coeff_one _ u₁ u₂ le_rfl h1 h2 hne).1
    · push Not at hne
      rcases hne with ⟨hu₁1, hu₂1⟩
      rw [hu₁1, hu₂1, genQuasiShuffleWord_one_left]
      exact one_mem_satohOne
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun u₁ hu₁ ↦
    hleft u₁ (mem_satohOne_iff.mp hw u₁ (Finsupp.mem_support_iff.mp hu₁)) (w.coeff u₁)

/-- Closure of $\mathfrak{H}^0$ under $\shuffle_{Sh}$. -/
theorem shDualShuffle_mem_satohZero {w v : HoffmanAlgebra}
    (hw : w ∈ SatohZero) (hv : v ∈ SatohZero) : shDualShuffle w v ∈ SatohZero := by
  rw [← satohTau_satohStuffle_satohTau hw hv]
  exact satohTau_mem_satohZero
    (satohStuffle_mem_satohZero (satohTau_mem_satohZero hw) (satohTau_mem_satohZero hv))

private lemma satohShuffle_letterSingle_mul (α β : HoffmanLetter) (w v : HoffmanAlgebra) :
    satohShuffle (letterSingle α * w) (letterSingle β * v) =
      letterSingle α * satohShuffle w (letterSingle β * v) +
        letterSingle β * satohShuffle (letterSingle α * w) v := by
  have hsingle (u₁ u₂ : HoffmanWord) (c d : ℚ) :
      satohShuffle (letterSingle α * MonoidAlgebra.single u₁ c)
          (letterSingle β * MonoidAlgebra.single u₂ d) =
        letterSingle α * satohShuffle (MonoidAlgebra.single u₁ c)
            (letterSingle β * MonoidAlgebra.single u₂ d) +
          letterSingle β * satohShuffle (letterSingle α * MonoidAlgebra.single u₁ c)
            (MonoidAlgebra.single u₂ d) := by
    have hc : MonoidAlgebra.single u₁ c = c • MonoidAlgebra.single u₁ 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    have hd : MonoidAlgebra.single u₂ d = d • MonoidAlgebra.single u₂ 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hc, hd, mul_smul_comm, mul_smul_comm,
      hsmul_bilin_rat satohShuffle, hsmul_bilin_rat satohShuffle, hsmul_bilin_rat satohShuffle,
      mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    simp only [letterSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    exact satohShuffle_of_mul_single α β u₁ u₂
  have hleft (u₁ : HoffmanWord) (c : ℚ) :
      satohShuffle (letterSingle α * MonoidAlgebra.single u₁ c) (letterSingle β * v) =
        letterSingle α * satohShuffle (MonoidAlgebra.single u₁ c) (letterSingle β * v) +
          letterSingle β * satohShuffle (letterSingle α * MonoidAlgebra.single u₁ c) v := by
    rw [← MonoidAlgebra.sum_coeff_single v]
    simp only [Finsupp.sum, Finset.mul_sum, map_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u₂ _ ↦ hsingle u₁ u₂ c (v.coeff u₂)
  rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u₁ _ ↦ hleft u₁ (w.coeff u₁)

/-- Difference operator $D(u, v) = u \shuffle_{Sh} v - u \shuffle v$ collecting all terms in
$u \shuffle_{Sh} v$ coming from $\diamond_{Sh}$. -/
noncomputable def shDualDiff : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  shDualShuffle - satohShuffle

lemma shDualDiff_def : shDualDiff = shDualShuffle - satohShuffle := by rfl

/-- Additive decomposition $u \shuffle_{Sh} v = u \shuffle v + D(u, v)$. -/
theorem shDualShuffle_eq_satohShuffle_add_shDualDiff (u v : HoffmanAlgebra) :
    shDualShuffle u v = satohShuffle u v + shDualDiff u v := by
  rw [shDualDiff_def, LinearMap.sub_apply, LinearMap.sub_apply, add_sub_cancel]

/-- Recursive identity for $D$ on nonempty words:
$D(\alpha w, \beta v) = \alpha D(w, \beta v) + \beta D(\alpha w, v) +
(\alpha \diamond_{Sh} \beta)(w \shuffle_{Sh} v)$. -/
theorem shDualDiff_letterSingle_mul (α β : HoffmanLetter) (w v : HoffmanAlgebra) :
    shDualDiff (letterSingle α * w) (letterSingle β * v) =
      letterSingle α * shDualDiff w (letterSingle β * v) +
        letterSingle β * shDualDiff (letterSingle α * w) v +
        diaSingle shDualDia α β * shDualShuffle w v := by
  simp only [shDualDiff_def, LinearMap.sub_apply, shDualShuffle_letterSingle_mul,
    satohShuffle_letterSingle_mul, mul_sub]
  abel

/-- Dual-stuffle formula for finite double shuffle: for all $w, v \in \mathfrak{H}^0$,
$\mathrm{ds}(w, v) = -\tau(D(\tau(w), \tau(v)))$. -/
theorem finiteDoubleShuffle_eq_neg_satohTau_shDualDiff {w v : HoffmanAlgebra}
    (hw : w ∈ SatohZero) (hv : v ∈ SatohZero) :
    finiteDoubleShuffle w v = -satohTau (shDualDiff (satohTau w) (satohTau v)) := by
  have hst : satohStuffle w v = satohTau (shDualShuffle (satohTau w) (satohTau v)) := by
    have h :=
      satohTau_satohStuffle_satohTau (satohTau_mem_satohZero hw) (satohTau_mem_satohZero hv)
    rw [satohTau_involutive, satohTau_involutive] at h
    have h' := congrArg satohTau h
    rw [satohTau_involutive] at h'
    exact h'
  rw [finiteDoubleShuffle_def, ← satohShuffle_satohTau w v, hst, shDualDiff_def,
    LinearMap.sub_apply, LinearMap.sub_apply, map_sub, neg_sub]

end ClassicalDualStuffle

/-! ### Section 2: Worked Example (`\mathrm{ds}(z_2, z_2)`) -/

section DualStuffleExample

private lemma satohZ_single_word (k : ℕ) :
    satohZ k = MonoidAlgebra.single (satohWordOfIndex [k]) 1 := by
  rw [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_pow,
    one_pow, MonoidAlgebra.single_mul_single, one_mul, satohWordOfIndex_cons,
    satohWordOfIndex_nil, mul_one]

private lemma satohZ_two_mem_zero : satohZ 2 ∈ SatohZero :=
  satohZ_single_word 2 ▸ single_mem_satohZero
    (Or.inr ⟨by simp [satohWordOfIndex_cons], by simp [satohWordOfIndex_cons]⟩) 1

private lemma satohTau_satohZ_two : satohTau (satohZ 2) = satohZ 2 := by
  rw [satohZ_def]
  norm_num
  rw [satohTau_mul, satohTau_satohY, satohTau_satohX]

/-- Explicit value $D(z_2, z_2) = -4 x^2 y^2 + x y^3$. -/
theorem shDualDiff_satohZ_two_two :
    shDualDiff (satohZ 2) (satohZ 2) =
      -(4 : ℚ) • (satohX ^ 2 * satohY ^ 2) + satohX * satohY ^ 3 := by
  have hz2 : satohZ 2 = letterSingle (R := ℚ) HoffmanLetter.x * letterSingle HoffmanLetter.y := by
    rw [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, pow_one]
  have hyy : shDualDiff (letterSingle (R := ℚ) HoffmanLetter.y) (letterSingle HoffmanLetter.y) =
      -wordSingle (FreeMonoid.of .y * FreeMonoid.of .y) := by
    have h1 : letterSingle (R := ℚ) HoffmanLetter.y = letterSingle .y * 1 := (mul_one _).symm
    rw [h1, shDualDiff_letterSingle_mul]
    simp [shDualDiff_def, diaSingle_shDualDia_y_y]
  have hxy : shDualDiff (letterSingle (R := ℚ) HoffmanLetter.x * letterSingle .y)
        (letterSingle .y) =
      -(2 : ℚ) • wordSingle (FreeMonoid.of .x * FreeMonoid.of .y * FreeMonoid.of .y) := by
    have h1 : letterSingle (R := ℚ) HoffmanLetter.y = letterSingle .y * 1 := (mul_one _).symm
    conv_lhs => arg 2; rw [h1]
    rw [shDualDiff_letterSingle_mul]
    have hdy : shDualDiff (letterSingle (R := ℚ) .y) (letterSingle .y * 1) =
        -wordSingle (FreeMonoid.of .y * FreeMonoid.of .y) := by
      rw [mul_one]; exact hyy
    have hd1 : shDualDiff (letterSingle (R := ℚ) .x * letterSingle .y) 1 = 0 := by
      simp [shDualDiff_def]
    have hsh1 : shDualShuffle (letterSingle (R := ℚ) .y) 1 = letterSingle .y :=
      shDualShuffle_one_right _
    rw [hdy, hd1, hsh1, diaSingle_shDualDia_x_y, mul_zero, add_zero]
    have hx_yy : (letterSingle (R := ℚ) .x : HoffmanAlgebra) *
          (-wordSingle (FreeMonoid.of .y * FreeMonoid.of .y)) =
        -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y * FreeMonoid.of .y) := by
      rw [letterSingle_def, wordSingle_def, ← MonoidAlgebra.single_neg,
        MonoidAlgebra.single_mul_single, mul_neg, mul_one, mul_assoc,
        MonoidAlgebra.single_neg, ← wordSingle_def]
    have hxy_y : (-wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y) : HoffmanAlgebra) *
          letterSingle .y =
        -wordSingle (FreeMonoid.of .x * FreeMonoid.of .y * FreeMonoid.of .y) := by
      rw [letterSingle_def, wordSingle_def, ← MonoidAlgebra.single_neg,
        MonoidAlgebra.single_mul_single, neg_mul, one_mul,
        MonoidAlgebra.single_neg, ← wordSingle_def]
    rw [hx_yy, hxy_y]
    module
  have hyx : shDualDiff (letterSingle (R := ℚ) .y)
        (letterSingle HoffmanLetter.x * letterSingle .y) =
      -(2 : ℚ) • wordSingle (FreeMonoid.of .x * FreeMonoid.of .y * FreeMonoid.of .y) := by
    have hswap : shDualDiff (letterSingle (R := ℚ) .y)
          (letterSingle HoffmanLetter.x * letterSingle .y) =
        shDualDiff (letterSingle .x * letterSingle .y) (letterSingle .y) := by
      simp only [shDualDiff_def, LinearMap.sub_apply, shDualShuffle_comm, satohShuffle_comm]
    rw [hswap, hxy]
  have hsh_xy_y : shDualShuffle (letterSingle (R := ℚ) HoffmanLetter.y) (letterSingle .y) =
      wordSingle (FreeMonoid.of .y * FreeMonoid.of .y) := by
    have h1 : letterSingle (R := ℚ) HoffmanLetter.y = letterSingle .y * 1 := (mul_one _).symm
    rw [h1, shDualShuffle_letterSingle_mul, shDualShuffle_one_left, shDualShuffle_one_right,
      shDualShuffle_one_left, diaSingle_shDualDia_y_y, mul_one]
    have hyy_mul : letterSingle (R := ℚ) HoffmanLetter.y * letterSingle .y =
        wordSingle (FreeMonoid.of .y * FreeMonoid.of .y) := by
      rw [letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
    rw [hyy_mul]
    abel_nf
    simp only [neg_one_smul, mul_one]
    abel
  rw [hz2, shDualDiff_letterSingle_mul, hxy, hyx, diaSingle_shDualDia_x_x, hsh_xy_y]
  have hx : letterSingle (R := ℚ) HoffmanLetter.x = satohX := by rw [satohX_def, hoffmanX_def]
  have hy : letterSingle (R := ℚ) HoffmanLetter.y = satohY := by rw [satohY_def, hoffmanY_def]
  have hxyy : wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y * FreeMonoid.of .y) =
      satohX * satohY * satohY := by
    rw [← hx, ← hy, letterSingle_def, letterSingle_def, wordSingle_def,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
  have hxy_w : wordSingle (R := ℚ) (FreeMonoid.of .x * FreeMonoid.of .y) = satohX * satohY := by
    rw [← hx, ← hy, letterSingle_def, letterSingle_def, wordSingle_def,
      MonoidAlgebra.single_mul_single, one_mul]
  have hyy_w : wordSingle (R := ℚ) (FreeMonoid.of .y * FreeMonoid.of .y) = satohY * satohY := by
    rw [← hy, letterSingle_def, wordSingle_def, MonoidAlgebra.single_mul_single, one_mul]
  simp only [hx, hxyy, hxy_w, hyy_w]
  simp only [pow_succ', pow_zero, mul_one, mul_smul_comm, mul_assoc]
  module

/-- Explicit finite double shuffle $\mathrm{ds}(z_2, z_2) = 4 z_3 z_1 - z_4$. -/
theorem finiteDoubleShuffle_satohZ_two_two :
    finiteDoubleShuffle (satohZ 2) (satohZ 2) =
      (4 : ℚ) • (satohZ 3 * satohZ 1) - satohZ 4 := by
  rw [finiteDoubleShuffle_eq_neg_satohTau_shDualDiff satohZ_two_mem_zero satohZ_two_mem_zero,
    satohTau_satohZ_two, shDualDiff_satohZ_two_two, map_add, map_smul,
    satohTau_mul, satohTau_mul, satohTau_satohX, satohTau_satohY_pow, satohTau_satohY_pow]
  have hx2 : satohTau (satohX ^ 2) = satohY ^ 2 := by
    rw [pow_two, satohTau_mul, satohTau_satohX, ← pow_two]
  rw [hx2, satohZ_def, satohZ_def, satohZ_def]
  have h1 : satohX ^ (3 - 1) * satohY * (satohX ^ (1 - 1) * satohY) =
      satohX ^ 2 * satohY ^ 2 := by
    simp [pow_succ', mul_assoc]
  have h2 : satohX ^ (4 - 1) * satohY = satohX ^ 3 * satohY := by simp
  rw [h1, h2]
  module

end DualStuffleExample

end Papers.arxiv_2303_12386
