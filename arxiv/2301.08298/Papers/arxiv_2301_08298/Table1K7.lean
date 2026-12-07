module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Table1Extended

/-!
# Table 1 ($k = 7$) Exact Outputs

This module formalizes the exact Table 1 ($k = 7$) outputs of Marta Llorente, María Eugenia Mera,
and Manuel Morán, *"On the Centred Hausdorff Measure of the Sierpinski Gasket"*
(`arXiv:2301.08298`):

1. `table1Point7`: $x_7 = f_{010}(z_2) = \mathrm{triPt}(1/4, 1/8) = (5/16, \sqrt{3}/16)$.
2. `table1Radius7`: $d_7 = \sqrt{21} / 32 \in [0.143205, 0.143206]$.
3. `discreteCenteredApprox_7_eq`:
   $C_7 = (2187 / 308)(\sqrt{21} / 16)^s \in [0.978694, 0.978695]$.
4. `discreteCenteredUpperBound_7_eq`:
   $C_7^{\sup} = (729 / 88)(\sqrt{21} / 16)^s \in [1.141809, 1.141810]$.
5. `discreteCenteredLowerBound_7_bounds`: $0.790389 \le C_7^{\inf} \le 0.790390$.
6. `table1_k7_theorem10`: Theorem 10 instantiated at $(x_7, d_7)$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section Table1K7

private lemma checkGridCert_nil (M fuel qStar cntStar qmin qmax : ℕ) :
    checkGridCert M fuel qStar cntStar qmin qmax [] = true := rfl

private lemma checkGridCert_cons (M fuel qStar cntStar qmin qmax a b : ℕ) (c : QCert)
    (rest : List (ℕ × ℕ × QCert)) :
    checkGridCert M fuel qStar cntStar qmin qmax ((a, b, c) :: rest) =
      (checkQCert M fuel qStar cntStar a b qmin qmax c &&
        checkGridCert M fuel qStar cntStar qmin qmax rest) := rfl

private lemma checkGridCert_append (M fuel qStar cntStar qmin qmax : ℕ)
    (l r : List (ℕ × ℕ × QCert)) :
    checkGridCert M fuel qStar cntStar qmin qmax (l ++ r) =
      (checkGridCert M fuel qStar cntStar qmin qmax l &&
        checkGridCert M fuel qStar cntStar qmin qmax r) := by
  induction l with
  | nil => rw [List.nil_append, checkGridCert_nil, Bool.true_and]
  | cons x xs ih =>
    rcases x with ⟨a, b, c⟩
    rw [List.cons_append, checkGridCert_cons, checkGridCert_cons, ih, Bool.and_assoc]

private def k7Certs0 : List (ℕ × ℕ × QCert) := [
  (16, 0, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.leaf 151 220 15 7))),
  (16, 1, .node 83 (.leaf 48 83 10 1) (.node 143 (.leaf 84 143 12 0) (.node 198 (.leaf 144 198 15
    7) (.leaf 199 220 15 4)))),
  (16, 2, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 174 (.leaf 133 174 14 7) (.leaf 175 220 15 7)))),
  (16, 3, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 156 (.leaf 124 156 13 4) (.node 192 (.leaf 157 192 14 7) (.leaf 193 220 15 4))))),
  (16, 4, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 111 (.leaf 84 111 11 0)
    (.node 138 (.leaf 112 138 12 7) (.node 168 (.leaf 139 168 13 7) (.node 198 (.leaf 169 198 15
    7) (.leaf 199 220 15 4)))))),
  (16, 5, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 102 (.leaf 84 102 11 0) (.node 120 (.leaf 103 120 11 7) (.node 138 (.leaf 121 138 12 4)
    (.node 162 (.leaf 139 162 13 7) (.node 188 (.leaf 163 188 14 7) (.leaf 189 220 15 7))))))),
  (16, 6, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 75 (.leaf 63 75 9 1) (.leaf 76 83 10 1)))
    (.node 92 (.leaf 84 92 10 0) (.node 102 (.leaf 93 102 11 4) (.node 111 (.leaf 103 111 11 8)
    (.node 123 (.leaf 112 123 12 4) (.node 138 (.leaf 124 138 12 7) (.node 155 (.leaf 139 155 13
    7) (.node 174 (.leaf 156 174 14 7) (.node 198 (.leaf 175 198 15 7) (.leaf 199 220 15
    4)))))))))),
  (16, 7, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 66 (.leaf 61 66 9 1) (.node 74 (.leaf 67 74
    9 1) (.node 78 (.leaf 75 78 9 1) (.leaf 79 83 10 1))))) (.node 90 (.leaf 84 90 10 0) (.node 96
    (.leaf 91 96 10 7) (.node 102 (.leaf 97 102 11 4) (.node 108 (.leaf 103 108 11 4) (.node 111
    (.leaf 109 111 11 4) (.node 116 (.leaf 112 116 11 4) (.node 126 (.leaf 117 126 12 4) (.node
    132 (.leaf 127 132 12 4) (.node 146 (.leaf 133 146 13 4) (.node 168 (.leaf 147 168 13 7)
    (.node 192 (.leaf 169 192 14 7) (.leaf 193 220 15 7))))))))))))),
  (16, 8, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 63 (.leaf 57 63 8 1) (.node 72 (.leaf 64 72
    9 6) (.node 75 (.leaf 73 75 9 1) (.node 78 (.leaf 76 78 9 1) (.leaf 79 83 10 1)))))) (.node 90
    (.leaf 84 90 10 0) (.node 96 (.leaf 91 96 10 4) (.node 102 (.leaf 97 102 11 7) (.node 108
    (.leaf 103 108 11 4) (.node 111 (.leaf 109 111 11 4) (.node 116 (.leaf 112 116 11 7) (.node
    126 (.leaf 117 126 12 7) (.node 132 (.leaf 127 132 12 7) (.node 146 (.leaf 133 146 13 7)
    (.node 168 (.leaf 147 168 13 7) (.node 195 (.leaf 169 195 14 7) (.leaf 196 220 15
    7))))))))))))),
  (16, 9, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 66 (.leaf 61 66 9 1) (.node 74 (.leaf 67 74
    9 1) (.node 78 (.leaf 75 78 9 1) (.leaf 79 83 10 1))))) (.node 90 (.leaf 84 90 10 0) (.node 96
    (.leaf 91 96 10 7) (.node 102 (.leaf 97 102 11 4) (.node 108 (.leaf 103 108 11 4) (.node 111
    (.leaf 109 111 11 4) (.node 116 (.leaf 112 116 11 4) (.node 126 (.leaf 117 126 12 4) (.node
    132 (.leaf 127 132 12 4) (.node 146 (.leaf 133 146 13 4) (.node 168 (.leaf 147 168 13 7)
    (.node 192 (.leaf 169 192 14 7) (.node 216 (.leaf 193 216 15 7) (.leaf 217 220 15
    4)))))))))))))),
  (16, 10, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 75 (.leaf 63 75 9 1) (.leaf 76 83 10 1)))
    (.node 92 (.leaf 84 92 10 0) (.node 102 (.leaf 93 102 11 4) (.node 111 (.leaf 103 111 11 8)
    (.node 123 (.leaf 112 123 12 4) (.node 138 (.leaf 124 138 12 7) (.node 155 (.leaf 139 155 13
    7) (.node 174 (.leaf 156 174 14 7) (.node 195 (.leaf 175 195 14 7) (.node 218 (.leaf 196 218
    15 7) (.leaf 219 220 15 4))))))))))),
  (16, 11, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 102 (.leaf 84 102 11 0) (.node 120 (.leaf 103 120 11 7) (.node 138 (.leaf 121 138 12 4)
    (.node 162 (.leaf 139 162 13 7) (.node 188 (.leaf 163 188 14 7) (.node 216 (.leaf 189 216 15
    7) (.leaf 217 220 15 4)))))))),
  (16, 12, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 111 (.leaf 84 111 11 0)
    (.node 138 (.leaf 112 138 12 7) (.node 168 (.leaf 139 168 13 7) (.node 195 (.leaf 169 195 14
    7) (.leaf 196 220 15 7)))))),
  (16, 13, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 156 (.leaf 124 156 13 4) (.node 191 (.leaf 157 191 14 7) (.leaf 192 220 15 7))))),
  (16, 14, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 174 (.leaf 133 174 14 7) (.node 210 (.leaf 175 210 15 7) (.leaf 211 220 15 4))))),
  (16, 15, .node 83 (.leaf 48 83 10 1) (.node 143 (.leaf 84 143 12 0) (.node 195 (.leaf 144 195 14
    4) (.leaf 196 220 15 4)))),
  (16, 16, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.node 207 (.leaf 151 207 15
    4) (.leaf 208 220 15 4)))),
  (17, 0, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.leaf 151 220 15 4))),
  (17, 1, .node 83 (.node 80 (.leaf 48 80 9 1) (.leaf 81 83 10 1)) (.node 138 (.leaf 84 138 12 0)
    (.node 200 (.leaf 139 200 15 7) (.leaf 201 220 15 4)))),
  (17, 2, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 128 (.leaf 84 128 12 0)
    (.node 180 (.leaf 129 180 14 7) (.leaf 181 220 15 4)))),
  (17, 3, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 156 (.leaf 117 156 13 7) (.node 207 (.leaf 157 207 15 7) (.leaf 208 220 15 4))))) ]

private def k7Certs1 : List (ℕ × ℕ × QCert) := [
  (17, 4, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 108 (.leaf 84 108 11 0)
    (.node 138 (.leaf 109 138 12 7) (.node 180 (.leaf 139 180 14 7) (.leaf 181 220 15 7))))),
  (17, 5, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 75 (.leaf 61 75 9 1) (.leaf 76 83 10 1)))
    (.node 99 (.leaf 84 99 10 0) (.node 116 (.leaf 100 116 11 4) (.node 138 (.leaf 117 138 12 7)
    (.node 171 (.leaf 139 171 14 7) (.node 216 (.leaf 172 216 15 7) (.leaf 217 220 15 4))))))),
  (17, 6, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 92 (.leaf 84 92 10 0) (.node 107 (.leaf 93 107 11 4) (.node 123 (.leaf 108 123 12 7)
    (.node 146 (.leaf 124 146 13 4) (.node 180 (.leaf 147 180 14 7) (.node 218 (.leaf 181 218 15
    7) (.leaf 219 220 15 4)))))))),
  (17, 7, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 63 (.leaf 57 63 8 1) (.node 72 (.leaf 64 72
    9 1) (.node 78 (.leaf 73 78 9 1) (.leaf 79 83 10 1))))) (.node 92 (.leaf 84 92 10 0) (.node
    102 (.leaf 93 102 11 4) (.node 111 (.leaf 103 111 11 4) (.node 126 (.leaf 112 126 12 4) (.node
    146 (.leaf 127 146 13 4) (.node 174 (.leaf 147 174 14 7) (.node 216 (.leaf 175 216 15 7)
    (.leaf 217 220 15 4))))))))),
  (17, 8, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 63 (.leaf 57 63 8 1) (.node 72 (.leaf 64 72
    9 1) (.node 78 (.leaf 73 78 9 1) (.leaf 79 83 10 1))))) (.node 92 (.leaf 84 92 10 0) (.node
    102 (.leaf 93 102 11 4) (.node 111 (.leaf 103 111 11 4) (.node 126 (.leaf 112 126 12 4) (.node
    146 (.leaf 127 146 13 4) (.node 174 (.leaf 147 174 14 7) (.node 216 (.leaf 175 216 15 7)
    (.leaf 217 220 15 4))))))))),
  (17, 9, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 92 (.leaf 84 92 10 0) (.node 107 (.leaf 93 107 11 4) (.node 123 (.leaf 108 123 12 7)
    (.node 146 (.leaf 124 146 13 4) (.node 174 (.leaf 147 174 14 7) (.node 210 (.leaf 175 210 15
    7) (.leaf 211 220 15 4)))))))),
  (17, 10, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 75 (.leaf 61 75 9 1) (.leaf 76 83 10 1)))
    (.node 99 (.leaf 84 99 10 0) (.node 116 (.leaf 100 116 11 4) (.node 138 (.leaf 117 138 12 7)
    (.node 170 (.leaf 139 170 14 7) (.node 200 (.leaf 171 200 15 7) (.leaf 201 220 15 4))))))),
  (17, 11, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 108 (.leaf 84 108 11 0)
    (.node 138 (.leaf 109 138 12 7) (.node 171 (.leaf 139 171 14 7) (.node 200 (.leaf 172 200 15
    7) (.leaf 201 220 15 4)))))),
  (17, 12, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 156 (.leaf 117 156 13 7) (.node 192 (.leaf 157 192 14 7) (.leaf 193 220 15 7))))),
  (17, 13, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 128 (.leaf 84 128 12 0)
    (.node 174 (.leaf 129 174 14 7) (.node 216 (.leaf 175 216 15 7) (.leaf 217 220 15 4))))),
  (17, 14, .node 83 (.node 80 (.leaf 48 80 9 1) (.leaf 81 83 10 1)) (.node 138 (.leaf 84 138 12 0)
    (.node 192 (.leaf 139 192 14 7) (.leaf 193 220 15 4)))),
  (17, 15, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.node 210 (.leaf 151 210 15
    7) (.leaf 211 220 15 4)))),
  (18, 0, .node 83 (.leaf 48 83 10 1) (.node 146 (.leaf 84 146 13 0) (.leaf 147 220 15 4))),
  (18, 1, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 207 (.leaf 133 207 15 7) (.leaf 208 220 15 4)))),
  (18, 2, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 182 (.leaf 124 182 14 7) (.leaf 183 220 15 4)))),
  (18, 4, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 146 (.leaf 109 146 13 7) (.node 195 (.leaf 147 195 14 4)
    (.leaf 196 220 15 4))))),
  (18, 5, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 66 (.leaf 57 66 9 1) (.node 80 (.leaf 67 80
    9 1) (.leaf 81 83 10 1)))) (.node 102 (.leaf 84 102 11 0) (.node 128 (.leaf 103 128 12 4)
    (.node 168 (.leaf 129 168 13 7) (.node 218 (.leaf 169 218 15 7) (.leaf 219 220 15 4)))))),
  (18, 6, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 99 (.leaf 84 99 10 0) (.node 120 (.leaf 100 120 11 7) (.node
    150 (.leaf 121 150 13 7) (.node 195 (.leaf 151 195 14 7) (.leaf 196 220 15 4)))))),
  (18, 8, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 99 (.leaf 84 99 10 0) (.node 120 (.leaf 100 120 11 7) (.node
    147 (.leaf 121 147 13 4) (.node 188 (.leaf 148 188 14 7) (.leaf 189 220 15 4)))))),
  (18, 9, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 66 (.leaf 57 66 9 1) (.node 80 (.leaf 67 80
    9 1) (.leaf 81 83 10 1)))) (.node 102 (.leaf 84 102 11 0) (.node 128 (.leaf 103 128 12 4)
    (.node 162 (.leaf 129 162 13 7) (.node 200 (.leaf 163 200 15 7) (.leaf 201 220 15 4)))))),
  (18, 10, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 146 (.leaf 109 146 13 7) (.node 188 (.leaf 147 188 14 7)
    (.leaf 189 220 15 7))))) ]

private def k7Certs2 : List (ℕ × ℕ × QCert) := [
  (18, 12, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 170 (.leaf 124 170 14 4) (.node 216 (.leaf 171 216 15 7) (.leaf 217 220 15 4))))),
  (18, 13, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 188 (.leaf 133 188 14 7) (.leaf 189 220 15 4)))),
  (18, 14, .node 83 (.leaf 48 83 10 1) (.node 146 (.leaf 84 146 13 0) (.node 207 (.leaf 147 207 15
    7) (.leaf 208 220 15 4)))),
  (19, 0, .node 83 (.leaf 48 83 10 1) (.node 143 (.leaf 84 143 12 0) (.leaf 144 220 15 4))),
  (19, 1, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 210 (.leaf 133 210 15 4) (.leaf 211 220 15 4)))),
  (19, 4, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 111 (.leaf 84 111 11 0) (.node 155 (.leaf 112 155 13 7) (.node 216 (.leaf 156 216 15 7)
    (.leaf 217 220 15 4))))),
  (19, 5, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 110 (.leaf 84 110 11 0) (.node 147 (.leaf 111 147 13 7)
    (.node 200 (.leaf 148 200 15 7) (.leaf 201 220 15 4))))),
  (19, 8, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 110 (.leaf 84 110 11 0) (.node 146 (.leaf 111 146 13 7)
    (.node 188 (.leaf 147 188 14 7) (.leaf 189 220 15 4))))),
  (19, 9, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 111 (.leaf 84 111 11 0) (.node 147 (.leaf 112 147 13 7) (.node 192 (.leaf 148 192 14 7)
    (.leaf 193 220 15 4))))),
  (19, 12, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 126 (.leaf 84 126 12 0)
    (.node 174 (.leaf 127 174 14 7) (.leaf 175 220 15 7)))),
  (19, 13, .node 83 (.leaf 48 83 10 1) (.node 132 (.leaf 84 132 12 0) (.node 191 (.leaf 133 191 14
    7) (.leaf 192 220 15 4)))),
  (20, 0, .node 83 (.leaf 48 83 10 1) (.node 138 (.leaf 84 138 12 0) (.leaf 139 220 15 4))),
  (20, 1, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 218 (.leaf 133 218 15 7) (.leaf 219 220 15 4)))),
  (20, 2, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 195 (.leaf 124 195 14 7) (.leaf 196 220 15 4)))),
  (20, 3, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 123 (.leaf 84 123 12 0) (.node 188 (.leaf 124 188 14 7) (.leaf 189 220 15 4)))),
  (20, 4, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 120 (.leaf 84 120 11 0) (.node 171 (.leaf 121 171 14 7)
    (.leaf 172 220 15 4)))),
  (20, 8, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 116 (.leaf 84 116 11 0) (.node 155 (.leaf 117 155 13 4)
    (.node 207 (.leaf 156 207 15 7) (.leaf 208 220 15 4))))),
  (20, 9, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 116 (.leaf 84 116 11 0) (.node 156 (.leaf 117 156 13 7) (.node 210 (.leaf 157 210 15 7)
    (.leaf 211 220 15 4))))),
  (20, 10, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 156 (.leaf 117 156 13 7) (.node 210 (.leaf 157 210 15 7) (.leaf 211 220 15 4))))),
  (20, 11, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 120 (.leaf 84 120 11 0)
    (.node 170 (.leaf 121 170 14 7) (.leaf 171 220 15 7)))),
  (20, 12, .node 83 (.leaf 48 83 10 1) (.node 123 (.leaf 84 123 12 0) (.node 174 (.leaf 124 174 14
    7) (.leaf 175 220 15 4)))) ]

private def k7Certs3 : List (ℕ × ℕ × QCert) := [
  (21, 0, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))),
  (21, 1, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 7))),
  (21, 2, .node 83 (.node 62 (.leaf 48 62 8 1) (.leaf 63 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 216 (.leaf 133 216 15 7) (.leaf 217 220 15 4)))),
  (21, 3, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 72 (.leaf 57 72 9 6) (.leaf 73 83 10 1)))
    (.node 128 (.leaf 84 128 12 0) (.node 198 (.leaf 129 198 15 7) (.leaf 199 220 15 4)))),
  (21, 8, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 72 (.leaf 57 72 9 6) (.leaf 73 83 10 1)))
    (.node 116 (.leaf 84 116 11 0) (.node 162 (.leaf 117 162 13 7) (.node 218 (.leaf 163 218 15 7)
    (.leaf 219 220 15 4))))),
  (21, 9, .node 83 (.node 62 (.leaf 48 62 8 1) (.leaf 63 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 162 (.leaf 117 162 13 7) (.node 218 (.leaf 163 218 15 7) (.leaf 219 220 15 4))))),
  (21, 10, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 168 (.leaf 117 168 13 7) (.leaf 169 220 15 7)))),
  (21, 11, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 120 (.leaf 84 120 11 0)
    (.node 168 (.leaf 121 168 13 7) (.leaf 169 220 15 4)))),
  (22, 0, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 146 (.leaf 84 146 13 0)
    (.leaf 147 220 15 4))),
  (22, 1, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))),
  (22, 2, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 75 (.leaf 57 75 9 6) (.leaf 76 83 10 1)))
    (.node 138 (.leaf 84 138 12 0) (.leaf 139 220 15 7))),
  (22, 8, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 74 (.leaf 57 74 9 1) (.leaf 75 83 10 1)))
    (.node 111 (.leaf 84 111 11 0) (.node 155 (.leaf 112 155 13 4) (.node 216 (.leaf 156 216 15 7)
    (.leaf 217 220 15 4))))),
  (22, 9, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 111 (.leaf 84 111 11 0)
    (.node 150 (.leaf 112 150 13 4) (.node 210 (.leaf 151 210 15 7) (.leaf 211 220 15 4))))),
  (22, 10, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 111 (.leaf 84 111 11 0)
    (.node 147 (.leaf 112 147 13 4) (.node 207 (.leaf 148 207 15 7) (.leaf 208 220 15 4))))),
  (23, 0, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 147 (.leaf 84 147 13 0)
    (.leaf 148 220 15 4))),
  (23, 1, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))),
  (23, 8, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 80 (.leaf 63 80 9 1) (.leaf 81 83 10 1)))
    (.node 110 (.leaf 84 110 11 0) (.node 155 (.leaf 111 155 13 7) (.node 218 (.leaf 156 218 15 7)
    (.leaf 219 220 15 4))))),
  (23, 9, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 110 (.leaf 84 110 11 0)
    (.node 150 (.leaf 111 150 13 7) (.node 216 (.leaf 151 216 15 7) (.leaf 217 220 15 4))))),
  (24, 0, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 150 (.leaf 84 150 13 0)
    (.leaf 151 220 15 4))),
  (24, 1, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))),
  (24, 2, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 75 (.leaf 57 75 9 6) (.leaf 76 83 10 1)))
    (.node 138 (.leaf 84 138 12 0) (.leaf 139 220 15 4))) ]

private def k7Certs4 : List (ℕ × ℕ × QCert) := [
  (24, 3, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 72 (.leaf 57 72 9 6) (.leaf 73 83 10 1)))
    (.node 132 (.leaf 84 132 12 0) (.node 216 (.leaf 133 216 15 7) (.leaf 217 220 15 4)))),
  (24, 4, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 123 (.leaf 84 123 12 0) (.node 192 (.leaf 124 192 14 7)
    (.leaf 193 220 15 4)))),
  (24, 5, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 116 (.leaf 84 116 11 0) (.node 174 (.leaf 117 174 14 7)
    (.leaf 175 220 15 4)))),
  (24, 6, .node 83 (.node 51 (.leaf 48 51 8 1) (.node 60 (.leaf 52 60 8 1) (.node 72 (.leaf 61 72
    9 1) (.leaf 73 83 10 1)))) (.node 111 (.leaf 84 111 11 0) (.node 162 (.leaf 112 162 13 4)
    (.leaf 163 220 15 4)))),
  (24, 7, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 66 (.leaf 57 66 9 1) (.leaf 67 83 10 1)))
    (.node 110 (.leaf 84 110 11 0) (.node 156 (.leaf 111 156 13 7) (.leaf 157 220 15 7)))),
  (24, 8, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 110 (.leaf 84 110 11 0) (.node 150 (.leaf 111 150 13 7) (.node 216 (.leaf 151 216 15 7)
    (.leaf 217 220 15 4))))),
  (25, 0, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 147 (.leaf 84 147 13 0)
    (.leaf 148 220 15 4))),
  (25, 1, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))),
  (25, 2, .node 83 (.node 62 (.leaf 48 62 8 1) (.leaf 63 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 4))),
  (25, 3, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 123 (.leaf 84 123 12 0) (.node 200 (.leaf 124 200 15 7) (.leaf 201 220 15 4)))),
  (25, 4, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 116 (.leaf 84 116 11 0) (.node 182 (.leaf 117 182 14 4) (.leaf 183 220 15 4)))),
  (25, 5, .node 83 (.node 56 (.leaf 48 56 8 1) (.node 66 (.leaf 57 66 9 1) (.node 80 (.leaf 67 80
    9 1) (.leaf 81 83 10 1)))) (.node 111 (.leaf 84 111 11 0) (.node 171 (.leaf 112 171 14 7)
    (.leaf 172 220 15 4)))),
  (25, 6, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 156 (.leaf 109 156 13 7) (.leaf 157 220 15 4)))),
  (25, 7, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 72 (.leaf 61 72 9 1) (.leaf 73 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 147 (.leaf 109 147 13 4) (.node 210 (.leaf 148 210 15 7)
    (.leaf 211 220 15 4))))),
  (26, 0, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 146 (.leaf 84 146 13 0)
    (.leaf 147 220 15 4))),
  (26, 1, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 4))),
  (26, 2, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 216 (.leaf 124 216 15 7) (.leaf 217 220 15 4)))),
  (26, 4, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 110 (.leaf 84 110 11 0) (.node 174 (.leaf 111 174 14 7) (.leaf 175 220 15 4)))),
  (26, 5, .node 83 (.node 60 (.leaf 48 60 8 1) (.node 75 (.leaf 61 75 9 1) (.leaf 76 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 162 (.leaf 109 162 13 7) (.leaf 163 220 15 4)))),
  (26, 6, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 75 (.leaf 63 75 9 1) (.leaf 76 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 155 (.leaf 109 155 13 7) (.leaf 156 220 15 7)))),
  (27, 0, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 143 (.leaf 84 143 12 0)
    (.leaf 144 220 15 4))) ]

private def k7Certs5 : List (ℕ × ℕ × QCert) := [
  (27, 1, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 4))),
  (27, 4, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 110 (.leaf 84 110 11 0)
    (.node 170 (.leaf 111 170 14 7) (.leaf 171 220 15 4)))),
  (27, 5, .node 83 (.node 62 (.leaf 48 62 8 1) (.node 78 (.leaf 63 78 9 1) (.leaf 79 83 10 1)))
    (.node 108 (.leaf 84 108 11 0) (.node 155 (.leaf 109 155 13 7) (.leaf 156 220 15 4)))),
  (28, 0, .node 83 (.leaf 48 83 10 1) (.node 138 (.leaf 84 138 12 0) (.leaf 139 220 15 4))),
  (28, 1, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 4))),
  (28, 2, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 210 (.leaf 124 210 15 7) (.leaf 211 220 15 4)))),
  (28, 3, .node 83 (.node 66 (.leaf 48 66 9 1) (.leaf 67 83 10 1)) (.node 116 (.leaf 84 116 11 0)
    (.node 182 (.leaf 117 182 14 7) (.leaf 183 220 15 4)))),
  (28, 4, .node 83 (.node 63 (.leaf 48 63 8 1) (.leaf 64 83 10 1)) (.node 111 (.leaf 84 111 11 0)
    (.node 156 (.leaf 112 156 13 4) (.leaf 157 220 15 4)))),
  (29, 0, .node 83 (.leaf 48 83 10 1) (.node 143 (.leaf 84 143 12 0) (.leaf 144 220 15 4))),
  (29, 1, .node 83 (.node 78 (.leaf 48 78 9 1) (.leaf 79 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.leaf 133 220 15 4))),
  (29, 2, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 128 (.leaf 84 128 12 0)
    (.node 207 (.leaf 129 207 15 7) (.leaf 208 220 15 4)))),
  (29, 3, .node 83 (.node 72 (.leaf 48 72 9 1) (.leaf 73 83 10 1)) (.node 123 (.leaf 84 123 12 0)
    (.node 182 (.leaf 124 182 14 7) (.leaf 183 220 15 4)))),
  (30, 0, .node 83 (.leaf 48 83 10 1) (.node 146 (.leaf 84 146 13 0) (.leaf 147 220 15 4))),
  (30, 1, .node 83 (.node 80 (.leaf 48 80 9 1) (.leaf 81 83 10 1)) (.node 138 (.leaf 84 138 12 0)
    (.leaf 139 220 15 7))),
  (30, 2, .node 83 (.node 75 (.leaf 48 75 9 1) (.leaf 76 83 10 1)) (.node 132 (.leaf 84 132 12 0)
    (.node 198 (.leaf 133 198 15 7) (.leaf 199 220 15 4)))),
  (31, 0, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.leaf 151 220 15 4))),
  (31, 1, .node 83 (.leaf 48 83 10 1) (.node 143 (.leaf 84 143 12 0) (.leaf 144 220 15 7))),
  (32, 0, .node 83 (.leaf 48 83 10 1) (.node 150 (.leaf 84 150 13 0) (.leaf 151 220 15 4))) ]

private def k7Certs : List (ℕ × ℕ × QCert) :=
  k7Certs0 ++ k7Certs1 ++ k7Certs2 ++ k7Certs3 ++ k7Certs4 ++ k7Certs5

private lemma k7Certs0_valid : checkGridCert 64 6 84 308 48 220 k7Certs0 = true := rfl

private lemma k7Certs1_valid : checkGridCert 64 6 84 308 48 220 k7Certs1 = true := rfl

private lemma k7Certs2_valid : checkGridCert 64 6 84 308 48 220 k7Certs2 = true := rfl

private lemma k7Certs3_valid : checkGridCert 64 6 84 308 48 220 k7Certs3 = true := rfl

private lemma k7Certs4_valid : checkGridCert 64 6 84 308 48 220 k7Certs4 = true := rfl

private lemma k7Certs5_valid : checkGridCert 64 6 84 308 48 220 k7Certs5 = true := rfl

private lemma k7Certs_valid : checkGridCert 64 6 84 308 48 220 k7Certs = true := by
  dsimp [k7Certs]
  rw [checkGridCert_append, checkGridCert_append, checkGridCert_append,
    checkGridCert_append, checkGridCert_append,
    k7Certs0_valid, k7Certs1_valid, k7Certs2_valid, k7Certs3_valid,
    k7Certs4_valid, k7Certs5_valid]
  rfl

private lemma k7Certs_covers : coversApproxGrid 6 16 32 k7Certs = true := rfl

private lemma approxTipCountSq_x7_val :
    approxTipCountSq 16 8 64 84 4096 10 64 6 0 0 1 = 308 := rfl

private lemma approxTipCountSq_x7_sub_lo_val :
    approxTipCountSq 16 8 64 (135392 * 135392) (1000000 * 1000000)
      135392 1000000 6 0 0 1 = 264 := rfl

private lemma approxTipCountSq_x7_sub_hi_val :
    approxTipCountSq 16 8 64 (135393 * 135393) (1000000 * 1000000)
      135393 1000000 6 0 0 1 = 264 := rfl

/-- Minimizing vertex $x_7 = f_{010}(z_2) = \mathrm{triPt}(1/4, 1/8) \in A_7 \cap S_{01}$ for
Table 1 ($k = 7$). -/
@[expose]
noncomputable def table1Point7 : EuclideanSpace ℝ (Fin 2) :=
  wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2)

/-- Minimizing radius $d_7 = \sqrt{21} / 32 \approx 0.143205$ for Table 1 ($k = 7$). -/
@[expose]
noncomputable def table1Radius7 : ℝ :=
  Real.sqrt 21 / 32

lemma table1Point7_eq_triPt :
    table1Point7 = triPt (((16 : ℕ) : ℝ) / (64 : ℕ)) (((8 : ℕ) : ℝ) / (64 : ℕ)) := by
  rw [table1Point7, f010_z2_eq_triPt]
  norm_num

lemma table1Radius7_sq :
    table1Radius7 ^ 2 = (84 : ℝ) / ((64 * 64 : ℕ) : ℝ) := by
  dsimp [table1Radius7]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma table1Radius7_pos : 0 < table1Radius7 := by
  dsimp [table1Radius7]; positivity

lemma table1Radius7_bounds :
    (143205 / 1000000 : ℝ) ≤ table1Radius7 ∧ table1Radius7 ≤ (143206 / 1000000 : ℝ) := by
  have h1 : (4582575 / 1000000 : ℝ) ≤ Real.sqrt 21 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 21 ≤ (4582576 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius7]
  constructor <;> linarith

lemma table1Point7_mem_candidates :
    (table1Point7, table1Radius7) ∈ discreteCenteredCandidates 7 := by
  let y7 : EuclideanSpace ℝ (Fin 2) :=
    wordMap sierpinskiSim [0, 0, 2, 1, 2, 1] (sierpinskiVertex 1)
  have hx7_approx : table1Point7 ∈ sierpinskiApproxSet 7 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 7), Set.mem_iUnion₂]
    refine ⟨[0, 1, 0, 2, 2, 2], ?_, sierpinskiVertex 2, ⟨2, rfl⟩, ?_⟩
    · rw [mem_sierpinskiWordsFinset_iff]; rfl
    · rw [show ([0, 1, 0, 2, 2, 2] : Word (Fin 3)) = [0, 1, 0] ++ [2, 2, 2] from rfl,
        wordMap_append, Function.comp_apply]
      dsimp [table1Point7]
      simp only [sierpinskiSim_vertex_self]
  have hx7_cyl : table1Point7 ∈ sierpinskiCylinder [0, 1] := by
    refine ⟨sierpinskiSim 0 (sierpinskiVertex 2), ?_, rfl⟩
    exact image_sierpinskiSim_sierpinskiGasket_subset 0
      ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2, rfl⟩
  have hy7_approx : y7 ∈ sierpinskiApproxSet 7 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 7), Set.mem_iUnion₂]
    refine ⟨[0, 0, 2, 1, 2, 1], ?_, sierpinskiVertex 1, ⟨1, rfl⟩, rfl⟩
    rw [mem_sierpinskiWordsFinset_iff]; rfl
  have hy7_tri : y7 = triPt (6 / 64) (10 / 64) := by
    have hwc : wordCoord [0, 0, 2, 1, 2, 1] = (5, 10) := rfl
    have hlen : ([0, 0, 2, 1, 2, 1] : Word (Fin 3)).length = 6 := rfl
    change wordMap sierpinskiSim [0, 0, 2, 1, 2, 1] (sierpinskiVertex 1) =
      triPt (6 / 64) (10 / 64)
    rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]
    norm_num
  have hx7_tri : table1Point7 = triPt (16 / 64) (8 / 64) := by
    simpa using table1Point7_eq_triPt
  have hdist : dist y7 table1Point7 = table1Radius7 := by
    have hsq : dist y7 table1Point7 ^ 2 = table1Radius7 ^ 2 := by
      rw [hy7_tri, hx7_tri, dist_sq_triPt, table1Radius7_sq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq table1Radius7_pos.le] at h1
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hr_bounds := table1Radius7_bounds
  classical
  simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product]
  refine ⟨⟨(table1Point7, y7), ⟨⟨hx7_approx, hx7_cyl⟩, hy7_approx⟩,
    Prod.ext rfl hdist⟩, ?_, ?_⟩
  · linarith
  · norm_num; linarith

lemma sierpinskiApproxMeasure_7_x7_ball :
    sierpinskiApproxMeasure 7 (Metric.closedBall table1Point7 table1Radius7) =
      ENNReal.ofReal ((308 : ℝ) * (1 / 3 : ℝ) ^ 7) := by
  rw [show (7 : ℕ) = 6 + 1 from rfl,
    sierpinskiApproxMeasure_eq_wordTipSum 6 Metric.isClosed_closedBall.measurableSet]
  have hle : table1Radius7 ≤ ((10 : ℕ) : ℝ) / (64 : ℕ) := by
    have := table1Radius7_bounds.2
    norm_num; linarith
  have hcnt := approxTipCountSq_eq_wordTipSum (cu := 16) (cv := 8) (cd := 64)
    (r := table1Radius7) (rSqN := 84) (rSqD := 4096) (rHiN := 10) (rHiD := 64)
    (by decide) (by decide) (by decide) table1Radius7_pos.le
    (by simpa using table1Radius7_sq) hle 6 []
  simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
  rw [approxTipCountSq_x7_val, ← table1Point7_eq_triPt] at hcnt
  rw [← hcnt]
  norm_num

lemma table1Point7_inv_density_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 7) sierpinskiDim
      table1Point7 table1Radius7)⁻¹).toReal =
      (2187 / 308 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 7) table1Point7
      table1Radius7_pos,
    sierpinskiApproxMeasure_7_x7_ball, ENNReal.toReal_ofReal (by positivity)]
  have h2d : 2 * table1Radius7 = Real.sqrt 21 / 16 := by
    dsimp [table1Radius7]; ring
  rw [h2d]
  ring

/-- Table 1 ($k = 7$) exact discrete approximation:
$C_7 = (2187 / 308)(\sqrt{21} / 16)^s \approx 0.978694$. -/
theorem discreteCenteredApprox_7_eq :
    discreteCenteredApprox 7 = (2187 / 308 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  have hne := discreteCenteredCandidates_nonempty (k := 7) (by decide)
  have hub : discreteCenteredApprox 7 ≤
      (2187 / 308 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne),
      ← table1Point7_inv_density_eq]
    exact Finset.inf'_le _ table1Point7_mem_candidates
  have hlb : (2187 / 308 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim ≤
      discreteCenteredApprox 7 := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.le_inf' hne _ fun cand hcand ↦ ?_
    classical
    simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hcand
    rcases hcand with ⟨⟨⟨x, y⟩, ⟨⟨hxA, hx01⟩, hyA⟩, rfl⟩, hd_lo, hd_hi⟩
    dsimp only at hxA hx01 hyA hd_lo hd_hi ⊢
    obtain ⟨a, b, rfl, hgrid⟩ := mem_sierpinskiApproxSet_triPt_grid hxA
    obtain ⟨c, e, rfl, _⟩ := mem_sierpinskiApproxSet_triPt_grid hyA
    have hx01' : triPt ((a : ℝ) / 64) ((b : ℝ) / 64) ∈ sierpinskiCylinder [0, 1] := by
      simpa only [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num] using hx01
    obtain ⟨ha16, hab32⟩ := sierpinskiCylinder_zero_one_triPt_bounds_m (m := 6) (by decide)
      (by simpa only [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num] using hx01')
    norm_num only at ha16 hab32
    norm_num only at hxA hx01 ⊢
    let q := natTriSqDiff a b c e
    have hq_sq : dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
        (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)) ^ 2 = (q : ℝ) / ((64 * 64 : ℕ) : ℝ) := by
      rw [dist_sq_triPt]
      have heq := natTriSqDiff_eq_real a b c e
      dsimp [q]
      have hdiv : (((c : ℝ) / 64 - (a : ℝ) / 64) ^ 2 +
            ((c : ℝ) / 64 - (a : ℝ) / 64) * ((e : ℝ) / 64 - (b : ℝ) / 64) +
            ((e : ℝ) / 64 - (b : ℝ) / 64) ^ 2) =
          (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) /
            ((64 * 64 : ℕ) : ℝ) := by
        norm_num; ring
      rw [hdiv, ← heq]
      norm_num
    have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
    have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
    have hdist_lo : (17320508 / 160000000 : ℝ) <
        dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64)) (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)) := by
      linarith
    have hdist_hi : dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
        (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)) < (232132 / 1000000 : ℝ) := by
      norm_num at hd_hi; linarith
    have hsq_lo : (17320508 / 160000000 : ℝ) ^ 2 < (q : ℝ) / ((64 * 64 : ℕ) : ℝ) := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_lo (by positivity) (by decide)
    have hsq_hi : (q : ℝ) / ((64 * 64 : ℕ) : ℝ) < (232132 / 1000000 : ℝ) ^ 2 := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_hi dist_nonneg (by decide)
    have hq_lo_R : (47 : ℝ) < q := by norm_num at hsq_lo; linarith
    have hq_hi_R : (q : ℝ) < 221 := by norm_num at hsq_hi; linarith
    have hq_lo : 48 ≤ q := Nat.lt_of_lt_of_le (by decide) (by exact_mod_cast hq_lo_R : 47 < q)
    have hq_hi : q ≤ 220 := Nat.lt_succ_iff.mp (by exact_mod_cast hq_hi_R)
    obtain ⟨cert, hcert_mem⟩ := coversApproxGrid_spec k7Certs_covers ha16 hab32 hgrid
    have hcert_ok := checkGridCert_mem hcert_mem k7Certs_valid
    have hd_pos : 0 < dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
        (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)) := by linarith
    have hsound := checkQCert_sound (by decide : 0 < 64) (by decide : 0 < 84)
      (by decide : 0 < 308) cert (by decide : 0 < 48) hq_lo hq_hi hcert_ok
      hd_pos table1Radius7_pos hq_sq table1Radius7_sq
    have hμ_eq : sierpinskiApproxMeasure 7
        (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
          (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
            (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) =
        ENNReal.ofReal ((wordTipSum [] 6 (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
          (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
            (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) : ℝ) * (1 / 3 : ℝ) ^ 7) := by
      rw [show (7 : ℕ) = 6 + 1 from rfl,
        sierpinskiApproxMeasure_eq_wordTipSum 6 Metric.isClosed_closedBall.measurableSet]
    have hμ_pos : 0 < sierpinskiApproxMeasure 7
        (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
          (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
            (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) :=
      sierpinskiApproxMeasure_pos_of_mem_approxSet (by decide : 1 ≤ 7) hxA
        (Metric.mem_closedBall_self dist_nonneg)
    have hsum_ne : wordTipSum [] 6 (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
        (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
          (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) ≠ 0 := by
      intro hw0
      rw [hμ_eq, hw0, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at hμ_pos
      exact lt_irrefl 0 hμ_pos
    have hsum_pos : 0 < (wordTipSum [] 6 (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
        (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
          (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsum_ne)
    rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 7)
      (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)) hd_pos, hμ_eq]
    have hmul_pos : 0 < (wordTipSum [] 6 (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
        (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
          (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) : ℝ) * (1 / 3 : ℝ) ^ 7 :=
      mul_pos hsum_pos (by positivity)
    rw [ENNReal.toReal_ofReal hmul_pos.le, le_div_iff₀ hmul_pos]
    have h2r : 2 * table1Radius7 = Real.sqrt 21 / 16 := by dsimp [table1Radius7]; ring
    rw [h2r] at hsound
    have hsound' : (wordTipSum [] 6 (Metric.closedBall (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))
        (dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
          (triPt ((a : ℝ) / 64) ((b : ℝ) / 64)))) : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim ≤
        (308 : ℝ) * (2 * dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
          (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))) ^ sierpinskiDim := by
      simpa only [Nat.cast_ofNat] using hsound
    calc ((2187 / 308 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim) *
          ((wordTipSum [] 6 _ : ℝ) * (1 / 3 : ℝ) ^ 7)
        = (1 / 308 : ℝ) * ((wordTipSum [] 6 _ : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim) := by
          ring
      _ ≤ (1 / 308 : ℝ) * ((308 : ℝ) * (2 * dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
            (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))) ^ sierpinskiDim) :=
          mul_le_mul_of_nonneg_left hsound' (by norm_num)
      _ = (2 * dist (triPt ((c : ℝ) / 64) ((e : ℝ) / 64))
            (triPt ((a : ℝ) / 64) ((b : ℝ) / 64))) ^ sierpinskiDim := by ring
  exact le_antisymm hub hlb

/-- Table 1 ($k = 7$) certified bounds on $C_7$:
$0.978694 \le C_7 \le 0.978695$. -/
theorem discreteCenteredApprox_7_bounds :
    (978694 / 1000000 : ℝ) ≤ discreteCenteredApprox 7 ∧
      discreteCenteredApprox 7 ≤ (978695 / 1000000 : ℝ) := by
  rw [discreteCenteredApprox_7_eq]
  obtain ⟨hlo, hhi⟩ := sqrt21_div_16_rpow_bounds
  constructor <;> linarith

/-- Table 1 ($k = 7$) exact upper bound at the minimizing ball $B(x_7, d_7)$:
$C_7^{\sup} = (729 / 88)(\sqrt{21} / 16)^s \approx 1.141810$. -/
theorem discreteCenteredUpperBound_7_eq :
    discreteCenteredUpperBound 7 table1Point7 table1Radius7 =
      (729 / 88 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  have h1 : (4582575 / 1000000 : ℝ) ≤ Real.sqrt 21 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 21 ≤ (4582576 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr_lo : (((135392 : ℕ) : ℝ) / (1000000 : ℕ)) ≤ table1Radius7 - (1 / 2 : ℝ) ^ 7 := by
    dsimp [table1Radius7]; norm_num; linarith
  have hr_hi : table1Radius7 - (1 / 2 : ℝ) ^ 7 ≤ (((135393 : ℕ) : ℝ) / (1000000 : ℕ)) := by
    dsimp [table1Radius7]; norm_num; linarith
  have hmeas_lo : sierpinskiApproxMeasure 7
      (Metric.closedBall table1Point7 (((135392 : ℕ) : ℝ) / (1000000 : ℕ))) =
      ENNReal.ofReal ((264 : ℝ) * (1 / 3 : ℝ) ^ 7) := by
    rw [show (7 : ℕ) = 6 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 6 Metric.isClosed_closedBall.measurableSet]
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := 16) (cv := 8) (cd := 64)
      (r := (((135392 : ℕ) : ℝ) / (1000000 : ℕ))) (rSqN := 135392 * 135392)
      (rSqD := 1000000 * 1000000) (rHiN := 135392) (rHiD := 1000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl 6 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    rw [approxTipCountSq_x7_sub_lo_val, ← table1Point7_eq_triPt] at hcnt
    rw [← hcnt]
    norm_num
  have hmeas_hi : sierpinskiApproxMeasure 7
      (Metric.closedBall table1Point7 (((135393 : ℕ) : ℝ) / (1000000 : ℕ))) =
      ENNReal.ofReal ((264 : ℝ) * (1 / 3 : ℝ) ^ 7) := by
    rw [show (7 : ℕ) = 6 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 6 Metric.isClosed_closedBall.measurableSet]
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := 16) (cv := 8) (cd := 64)
      (r := (((135393 : ℕ) : ℝ) / (1000000 : ℕ))) (rSqN := 135393 * 135393)
      (rSqD := 1000000 * 1000000) (rHiN := 135393) (rHiD := 1000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl 6 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    rw [approxTipCountSq_x7_sub_hi_val, ← table1Point7_eq_triPt] at hcnt
    rw [← hcnt]
    norm_num
  have hmeas : sierpinskiApproxMeasure 7
      (Metric.closedBall table1Point7 (table1Radius7 - (1 / 2 : ℝ) ^ 7)) =
      ENNReal.ofReal ((264 : ℝ) * (1 / 3 : ℝ) ^ 7) :=
    le_antisymm
      ((measure_mono (Metric.closedBall_subset_closedBall hr_hi)).trans_eq hmeas_hi)
      (hmeas_lo.symm.trans_le (measure_mono (Metric.closedBall_subset_closedBall hr_lo)))
  rw [discreteCenteredUpperBound_def, hmeas, ENNReal.toReal_ofReal (by positivity),
    show 2 * table1Radius7 = Real.sqrt 21 / 16 by dsimp [table1Radius7]; ring]
  ring

/-- Table 1 ($k = 7$) certified bounds on $C_7^{\sup}$:
$1.141809 \le C_7^{\sup} \le 1.141810$. -/
theorem discreteCenteredUpperBound_7_bounds :
    (1141809 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 7 table1Point7 table1Radius7 ∧
      discreteCenteredUpperBound 7 table1Point7 table1Radius7 ≤ (1141810 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_7_eq]
  obtain ⟨hlo, hhi⟩ := sqrt21_div_16_rpow_bounds
  constructor <;> linarith

private lemma sqrt21_div_16_rpow_lo8 :
    (93036368 / 100000000 : ℝ) * (4 / 27 : ℝ) ≤ (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  have hx_pos : 0 < Real.sqrt 21 / 16 := by positivity
  have hx_lt1 : Real.sqrt 21 / 16 < 1 := by
    have := table1Radius7_bounds.2
    dsimp [table1Radius7] at this; linarith
  have hx_sq : (Real.sqrt 21 / 16) ^ 2 = (21 : ℝ) / 256 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx_lb : (458257569 / 1600000000 : ℝ) ≤ Real.sqrt 21 / 16 := by
    have h1 : (458257569 / 100000000 : ℝ) ≤ Real.sqrt 21 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le sierpinskiDim_lt_24727_15601.le
  have hnat : natPowAux 372145472 15 15601 * (natPowAux 256 15 12363 * 1600000000) ≤
      natPowAux 21 15 12363 * 458257569 * natPowAux 2700000000 15 15601 := by decide
  rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 12363 (by decide),
    natPowAux_eq_pow _ 15 12363 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)] at hnat
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  have hpow : ((93036368 / 100000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ) ≤
      (Real.sqrt 21 / 16) ^ (24727 : ℕ) := by
    have hev : (Real.sqrt 21 / 16) ^ (24727 : ℕ) =
        ((Real.sqrt 21 / 16) ^ 2) ^ (12363 : ℕ) * (Real.sqrt 21 / 16) := by
      rw [show (24727 : ℕ) = 2 * 12363 + 1 from rfl, pow_add, pow_mul, pow_one]
    have hq : ((93036368 / 100000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ) ≤
        ((21 : ℝ) / 256) ^ (12363 : ℕ) * (458257569 / 1600000000 : ℝ) := by
      rw [show (93036368 / 100000000 : ℝ) * (4 / 27 : ℝ) =
          (372145472 : ℝ) / 2700000000 by norm_num,
        div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    calc ((93036368 / 100000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ)
        ≤ ((21 : ℝ) / 256) ^ (12363 : ℕ) * (458257569 / 1600000000 : ℝ) := hq
      _ ≤ ((21 : ℝ) / 256) ^ (12363 : ℕ) * (Real.sqrt 21 / 16) := by gcongr
      _ = (Real.sqrt 21 / 16) ^ (24727 : ℕ) := by rw [hev, hx_sq]
  exact (rat_le_rpow_of_nat (by decide : 0 < 15601) hx_pos hpow).trans h1

/-- Table 1 ($k = 7$) certified bounds on $C_7^{\inf}$:
$0.790389 \le C_7^{\inf} \le 0.790390$. -/
theorem discreteCenteredLowerBound_7_bounds :
    (790389 / 1000000 : ℝ) ≤ discreteCenteredLowerBound 7 ∧
      discreteCenteredLowerBound 7 ≤ (790390 / 1000000 : ℝ) := by
  rw [discreteCenteredLowerBound_def, discreteCenteredScaleFactor_def,
    show (7 : ℕ) - 1 = 6 by rfl]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hbase_eq : 1 + (1 / 2 : ℝ) ^ 6 * (16 / Real.sqrt 3) =
      (1 + 1 / (4 * Real.sqrt 3)) := by ring
  rw [hbase_eq, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have hinv_eq : (1 + 1 / (4 * Real.sqrt 3))⁻¹ =
      (4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1) := by
    have : 0 < Real.sqrt 3 := by positivity
    field_simp
  rw [hinv_eq]
  have hbase_pos : 0 < (4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1) := by positivity
  have hbase_lt1 : (4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hbase_lo : (69282032 / 79282032 : ℝ) ≤ (4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hbase_hi : (4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1) ≤ (69282036 / 79282036 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hK_lo : (80759544 / 100000000 : ℝ) ≤
      ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ sierpinskiDim := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le
      sierpinskiDim_lt_24727_15601.le
    have h2 : (69282032 / 79282032 : ℝ) ^ (24727 / 15601 : ℝ) ≤
        ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ (24727 / 15601 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase_lo (by positivity)
    have hnat : natPowAux 80759544 15 15601 * natPowAux 79282032 15 24727 ≤
        natPowAux 69282032 15 24727 * natPowAux 100000000 15 15601 := by decide
    rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 24727 (by decide),
      natPowAux_eq_pow _ 15 24727 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : (80759544 / 100000000 : ℝ) ^ (15601 : ℕ) ≤
        (69282032 / 79282032 : ℝ) ^ (24727 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact (rat_le_rpow_of_nat (by decide : 0 < 15601) (by positivity) hpow).trans (h2.trans h1)
  have hK_hi : ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ sierpinskiDim ≤
      (80759547 / 100000000 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le
      sierpinskiDim_gt_1054_665.le
    have h2 : ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ (1054 / 665 : ℝ) ≤
        (69282036 / 79282036 : ℝ) ^ (1054 / 665 : ℝ) :=
      Real.rpow_le_rpow hbase_pos.le hbase_hi (by positivity)
    have hnat : natPowAux 69282036 11 1054 * natPowAux 100000000 11 665 ≤
        natPowAux 80759547 11 665 * natPowAux 79282036 11 1054 := by decide
    rw [natPowAux_eq_pow _ 11 1054 (by decide), natPowAux_eq_pow _ 11 665 (by decide),
      natPowAux_eq_pow _ 11 665 (by decide), natPowAux_eq_pow _ 11 1054 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : (69282036 / 79282036 : ℝ) ^ (1054 : ℕ) ≤
        (80759547 / 100000000 : ℝ) ^ (665 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (h2.trans (rpow_le_rat_of_nat (by positivity) (by decide : 0 < 665)
      (by positivity) hpow))
  have hC_lo : (97869426 / 100000000 : ℝ) ≤ discreteCenteredApprox 7 := by
    rw [discreteCenteredApprox_7_eq]
    linarith [sqrt21_div_16_rpow_lo8]
  have hC_hi : discreteCenteredApprox 7 ≤ (97869429 / 100000000 : ℝ) := by
    rw [discreteCenteredApprox_7_eq]
    linarith [sqrt21_div_16_rpow_bounds.2]
  constructor
  · calc (790389 / 1000000 : ℝ)
        ≤ (80759544 / 100000000 : ℝ) * (97869426 / 100000000 : ℝ) := by norm_num
      _ ≤ ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ sierpinskiDim *
            discreteCenteredApprox 7 :=
          mul_le_mul hK_lo hC_lo (by positivity) (by positivity)
  · calc ((4 * Real.sqrt 3) / (4 * Real.sqrt 3 + 1)) ^ sierpinskiDim * discreteCenteredApprox 7
        ≤ (80759547 / 100000000 : ℝ) * (97869429 / 100000000 : ℝ) :=
          mul_le_mul hK_hi hC_hi (by positivity) (by positivity)
      _ ≤ (790390 / 1000000 : ℝ) := by norm_num

/-- Theorem 10 instantiated at Table 1's $k = 7$ minimizer $(x_7, d_7)$:
$0.790389 \le C_7^{\inf} \le C^s(S) \le C_7^{\sup} \le 1.141810$. -/
theorem table1_k7_theorem10 :
    discreteCenteredLowerBound 7 ≤
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 7 table1Point7 table1Radius7 :=
  discreteCentered_bounds (k := 7) (by decide) table1Point7_mem_candidates
    (table1Point7_inv_density_eq.trans discreteCenteredApprox_7_eq.symm)

end Table1K7

end Papers.arxiv_2301_08298
