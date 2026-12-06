module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
import Mathlib.Tactic
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $37 \le k \le 58$

Verifies 5-dimensional inhomogeneous LLL certificates for $37 \le k \le 58$ using
`checkFiveDCert` and `smallK_le_620_of_fiveDCert` from `SmallKCore.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def cert37 : FiveDCert where
  k := 37; b := 580; Q := 598; N := 18
  uLo := ((0x2000000012800 * radix256 +
    0x1030000010d30800133a5ae017573a0c1d8a4de72e8c3ea25f462d2af86a9) * radix256 +
    0xb018bcb6174a13ec484ae6b415b426738af4e5f80dd0edd4d8e98dff3e32c44b)
  uHi := ((0x2000000012800 * radix256 +
    0x1030000010d30800133a5ae017573a0c1d8a4de72e8c3ea25f462d2af86a9) * radix256 +
    0xb018bcb6174a13ec484ae6b415b426738af4e5f80dd0edd4d8e98dff3e32c450)
  w0 := -((0x6850e0a903936be940d5a796a911e874a74a88a4c9bd60086ed * radix256 +
      0xead04dd477f7c27d1fb99d25d79b59f4e3b9e3e6a3a743cea7c2c1454f5f8e0e) : ℤ)
  w1 := -((0xa5563ac3b8dccf6ced019b071a343884da2f2392079e2924052 * radix256 +
      0x1d2e52a2dd2b9fb4abad520897d51dd49472c0c1819c98510088d47f99f4eb7c) : ℤ)
  w2 := -((0xf236ce36a149a554adb79413b3fd54db394991e15d19b9e6c26 * radix256 +
      0xa077ed3304f79a682acf2a0ae4039b9aa3bafb2d92563b032b3e446035369bd8) : ℤ)
  w3 := -((0x124da11cbaedcccd4108e621c138ade707d98c64cf9acda373e4 * radix256 +
      0x31ad4bc247dd088c1e7980fd1e56ae8235e4ff604b0ec5e9a8c1080bcea214f2) : ℤ)
  w4 := -((0x6850e0a901396feeee2c6d3e635d2bc5754635f5e4dd698426d * radix256 +
      0xc6897d7661a5c1688383c0b263e8d5d81b01f71d301e2b2c2a574e07b14dceaf) : ℤ)
  q := ((0x3d055a1b06ce2d69a234c6d82c51977a30d942c62e91e2e5485 * radix256 +
     0x559e874e79d91cc65da1bf974afe76807bb22e503c6f2f9a4b6d5252bd69472d) : ℤ)
  nUb := 0xbfb8ba95e1dd69a6d324556029d0

private lemma cert37_ok : checkFiveDCert cert37 = true := by decide +kernel

private theorem smallK_37_le_620 {n : ℕ} (hn : 37 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 37 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (37 : ℝ) ^ 7 * Real.log 37 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert37 cert37_ok hn hp hn_ub

private def cert38 : FiveDCert where
  k := 38; b := 580; Q := 598; N := 17
  uLo := ((0x1000000004c00 * radix256 +
    0x22240000123750000aafed0006a8e3308453a66f05a5fb8d2f5dcc36caa1) * radix256 +
    0xf7e76d822fe01434bf32bde9510e98e64c0006504a6b9caa632f6acd272260dc)
  uHi := ((0x1000000004c00 * radix256 +
    0x22240000123750000aafed0006a8e3308453a66f05a5fb8d2f5dcc36caa1) * radix256 +
    0xf7e76d822fe01434bf32bde9510e98e64c0006504a6b9caa632f6acd272260e1)
  w0 := -((0x810f2ba1e7e252614b99c1495cc9f874aefd4e24ba30caa8c848 * radix256 +
      0xf0b5df64897e0ac804dd809f1271362d48835f224174e0bc3571643ce982e982) : ℤ)
  w1 := -((0xcc8dd8a0a30c2581042574434afe4d5e2631385421cd06e02af4 * radix256 +
      0xd1967559810b092995a72d6de5ea2f353be302d8893672ab00a22659207a4650) : ℤ)
  w2 := -((0x12baa93fcb3042e0dd18770ad76d684445c96a004919dac38109c * radix256 +
      0xa2423eff801b6f3f196dfc0f8f8aa53214b894a0dc2813736c411e445b4e03c5) : ℤ)
  w3 := -((0x16a50ad813d591c4f6fb7c601f3adf42e45087d561bce5ab57ea1 * radix256 +
      0x6cd64fa7cd158195886215bd2795bc0e9af083b34249e79266bbf32caed2ca4a) : ℤ)
  w4 := -((0x810f2ba1e66def7c40655da158b5f68c197b406a49c1ebacaedc * radix256 +
      0xbcef072010efd0fa08f5f0baeab7a0072b33e545715caaa2c05dfe2fbdb35f9a) : ℤ)
  q := ((0x4b7eacfeef0b9a5e5095cb9d634cc175ae6ef53bf5560e44e17c * radix256 +
     0x96b760afa3743775a4afe5bcccb67c5576ac9c7b475714a5cff8c6e7f2971eac) : ℤ)
  nUb := 0xe711ffcc85c622a89c50634f6320

private lemma cert38_ok : checkFiveDCert cert38 = true := by decide +kernel

private theorem smallK_38_le_620 {n : ℕ} (hn : 38 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 38 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (38 : ℝ) ^ 7 * Real.log 38 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert38 cert38_ok hn hp hn_ub

private def cert39 : FiveDCert where
  k := 39; b := 585; Q := 603; N := 17
  uLo := ((0x10000000027000 * radix256 +
    0x8fd00000275d70000bd90f3003c99751b1432759069f0c62b12a80554375) * radix256 +
    0xd42eb4f2b9ce9d38f956a980ab6bb89d00f3780460df6136175e79da27b5064e)
  uHi := ((0x10000000027000 * radix256 +
    0x8fd00000275d70000bd90f3003c99751b1432759069f0c62b12a80554375) * radix256 +
    0xd42eb4f2b9ce9d38f956a980ab6bb89d00f3780460df6136175e79da27b50653)
  w0 := -((0x7e72ee6bf4f7e83b07bafa1dd12e0c04926dd1ca9f85273a2887 * radix256 +
      0xc110cf3da3a1b1b3e0f6203a4b12da717d6395dd3e2b98c3e613e1314bc825a7) : ℤ)
  w1 := -((0xc86ab657ebb6a012e3e175e11beba9ca0c8c40bccd6475a6d620 * radix256 +
      0x98bb1f5dc9526aeb10518e412d08bc4478bb12b18bc40846d3c0368bbc6dae4f) : ℤ)
  w2 := -((0x1259af9949d3b1e2fd2e03645c5a7f65112ccac6826820c647dd2 * radix256 +
      0x4b8ef566a49c8a920705fda7eb3d8084f7665d0c95c9fd1134b26ee6e573830c) : ℤ)
  w3 := -((0x162fcb18399c27d2c7c24e6af40d58c70c7a8c54770f3bce801c3 * radix256 +
      0xf467b63d14c8d97851f4bb918dcae36efa503dccab850797cb3628e4d04ac5f0) : ℤ)
  w4 := -((0x7e72ee6bf4417ad935f19e22cfe0b3e72daa2337360aabaa9882 * radix256 +
      0x51290c7919c13408f075115a231ae184ef3d262c66b31c9b7fa5a3772bdd581d) : ℤ)
  q := ((0x49f7c7ec10dfb7da95289eb00eaded455139db56d8b0afdafdea * radix256 +
     0x37157551479c2ab06f0cd3401a65fa648f8d89f753e44b09e65077ebc61b8e33) : ℤ)
  nUb := 0x1296b43d1d78a93f71077bf2c77e4

private lemma cert39_ok : checkFiveDCert cert39 = true := by decide +kernel

private theorem smallK_39_le_620 {n : ℕ} (hn : 39 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 39 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (39 : ℝ) ^ 7 * Real.log 39 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert39 cert39_ok hn hp hn_ub

private def cert40 : FiveDCert where
  k := 40; b := 585; Q := 603; N := 16
  uLo := ((0x800000000a000 * radix256 +
    0x12e8000002a738000068ce1900112d1c2a02ef50e9b3045c55e7795ebc10) * radix256 +
    0x3c57c7667d3baf9fd631804f4494185ab1785ba16db4745f85ee62ddb3754dcd)
  uHi := ((0x800000000a000 * radix256 +
    0x12e8000002a738000068ce1900112d1c2a02ef50e9b3045c55e7795ebc10) * radix256 +
    0x3c57c7667d3baf9fd631804f4494185ab1785ba16db4745f85ee62ddb3754dd2)
  w0 := ((0x4492224a3f9586e26e0045f61e27f0ce65661ce6f8f5c5a7a1ecb * radix256 +
     0x5c5537f3245aabc75577577de29326fb0174e23aecdc32ca6b27c5408ab1cf56) : ℤ)
  w1 := ((0x6caea4df8dc129a201f678e84d665e0d9aeaf3623f5f4f0db53e7 * radix256 +
     0x6b4c012d6e40b90c2f5cda5e2fe54f1d58e803c5a2974170c1c2a880c2ce2a31) : ℤ)
  w2 := ((0x9f376fd16cffc65ae6a7b2e2d54ec05470fc6b66056ab84987d36 * radix256 +
     0x1536e212de096033bfb40d262e2cff741433352123fabf7fe632ac54dd8c3f5b) : ℤ)
  w3 := ((0xc080af308686d3dbe4dd5113dcda61e698d5c57b717213a037fc9 * radix256 +
     0xe4fb186b9c7b9fb7a7aca1d8f2f05304b1147f639aaeb2be1a3f8bd8fb20ffce) : ℤ)
  w4 := ((0x4492224a3f641040e51761191e0f741148d266eb48aa63d8fda40 * radix256 +
     0x553ee04caa6dd2cc3fe1198358050332181f4183c0593254af5c88304cbf6694) : ℤ)
  q := -((0x281c82955572c1d963def93af73818eafe3740e9921775cc67b94 * radix256 +
      0x3cbc2d391f659f7bac576c79f2152efe0e967249ead7f3c3549c7138f99a1dae) : ℤ)
  nUb := 0x163169d105d563fde2c50e7a10000

private lemma cert40_ok : checkFiveDCert cert40 = true := by decide +kernel

private theorem smallK_40_le_620 {n : ℕ} (hn : 40 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 40 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (40 : ℝ) ^ 7 * Real.log 40 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert40 cert40_ok hn hp hn_ub

private def cert41 : FiveDCert where
  k := 41; b := 585; Q := 603; N := 16
  uLo := ((0x4000000002900 * radix256 +
    0x27b8000002db1d000039ccff0004da7bd1606cc589e9c9d1641fcc8d3b5) * radix256 +
    0x565b4f2518316c3532725940c082ed7584998275a4974bb3defee26eab3ed530)
  uHi := ((0x4000000002900 * radix256 +
    0x27b8000002db1d000039ccff0004da7bd1606cc589e9c9d1641fcc8d3b5) * radix256 +
    0x565b4f2518316c3532725940c082ed7584998275a4974bb3defee26eab3ed535)
  w0 := -((0x8e768d9eb01932d890270ea190ff75d248fd00e3ec710ba8562f * radix256 +
      0xd59f1ac1899cc1f5578294b5528923fbc87e0e787924580d488a75c3b5b8c117) : ℤ)
  w1 := -((0xe1cc758e928935fcd5f1084951b1a8125988d7ec6c0ce9959bda * radix256 +
      0x63fb60b80480689aeb8426514f1d849f3c09677a0316898b4383ff68f1f6868a) : ℤ)
  w2 := -((0x14aca008ac21a8f66791725e37d25c8d14b257dd09a8cf28a2ec1 * radix256 +
      0x9d22bda1abba7b4a8851b37df3ea43b0cd6cdea3ef0dcaec7f1c118a5f9c86ad) : ℤ)
  w3 := -((0x18ff1c97bb028c1f2774fce30659450192c59ba55874f94356ffe * radix256 +
      0xad4e7b070ee8d0cb53b83858b9f538698325a7dc1da4d4f2e17928284297b9d7) : ℤ)
  w4 := -((0x8e768d9eafe5d0dfd7ec8feb3720fd532daaa99c1713f613e50b * radix256 +
      0x7adcedbf3017ab0470f537a293dbb7bfc2d8a6da8e270115849ef0aab69fe657) : ℤ)
  q := ((0x5355e7efea32cf60197596f51a538979603a1a8fc0753f68d702 * radix256 +
     0xa1b31b37db4c4e651880e9fb908794261f34160ef4d5c471d0ef0512c2e16186) : ℤ)
  nUb := 0x1a616a444d7aa248dc1c07485cbf4

private lemma cert41_ok : checkFiveDCert cert41 = true := by decide +kernel

private theorem smallK_41_le_620 {n : ℕ} (hn : 41 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 41 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (41 : ℝ) ^ 7 * Real.log 41 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert41 cert41_ok hn hp hn_ub

private def cert42 : FiveDCert where
  k := 42; b := 590; Q := 608; N := 16
  uLo := ((0x40000000015000 * radix256 +
    0xa6b0000006232c00003f9b0f4002bc1ebc001f626b804b7357ab4af551b) * radix256 +
    0x40cb2b0039dec5952d51d95d7a072dc126af77ea5bd0fefe6476a306d8db2dbf)
  uHi := ((0x40000000015000 * radix256 +
    0xa6b0000006232c00003f9b0f4002bc1ebc001f626b804b7357ab4af551b) * radix256 +
    0x40cb2b0039dec5952d51d95d7a072dc126af77ea5bd0fefe6476a306d8db2dc4)
  w0 := ((0x1fc838371de73336354b384c293b458e6abc7ccc5167a4d1f74afa * radix256 +
     0x4abcb998050a1c477fd1739c242800e652a92a6eac8ec64a7c6700ca2f297e9d) : ℤ)
  w1 := ((0x325f9a5ae433400dbde90d6bdba18c4bc45e40f4d28373eb532830 * radix256 +
     0x5f6666b72fa0c5cb56ec7392e8840ac33b7875f8162e1bef4eaf9893f8a44f2) : ℤ)
  w2 := ((0x49cbb783c7aad4f763d92cbc89707874f18a207c35bbaf19566c9b * radix256 +
     0xcca029050ac85e2d01b8ff2b3e2b714de181ece2b39da2b9104562b3e44d70a1) : ℤ)
  w3 := ((0x59394190cdc16abb77e15859f523116065d9132c63261298675cd0 * radix256 +
     0x6df592fc88755f4c7ea216f8d6a37e7ac6a4886f70a8d2fb989d17a6d2be9eb2) : ℤ)
  w4 := ((0x1fc838371de177f387fcb6aece47f7e3c40f3a3f291477a01c18b4 * radix256 +
     0x26061563d65cfe16c33f0aab711625f4f4006d0b9e8adbc71fe2604280cad4c9) : ℤ)
  q := -((0x12976223c72f662c631fc5e7a61393b8c8760f08d59b4c60520389 * radix256 +
      0x42656b2f0bc8ab317e790b5aa40ba28cf45c2c029e404b1bf7d5eed131ea34f1) : ℤ)
  nUb := 0x21752235e73f435556672e82d3100

private lemma cert42_ok : checkFiveDCert cert42 = true := by decide +kernel

private theorem smallK_42_le_620 {n : ℕ} (hn : 42 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 42 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (42 : ℝ) ^ 7 * Real.log 42 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert42 cert42_ok hn hp hn_ub

private def cert43 : FiveDCert where
  k := 43; b := 590; Q := 608; N := 15
  uLo := ((0x20000000005600 * radix256 +
    0x15d600000069566000022eb2bc000c4b41c8204833c44aa9b53490f7c2f) * radix256 +
    0x60a211d3881666bdb96c3b62e274fabfdfd8820c7cb3c49946279c2ab95dbd4e)
  uHi := ((0x20000000005600 * radix256 +
    0x15d600000069566000022eb2bc000c4b41c8204833c44aa9b53490f7c2f) * radix256 +
    0x60a211d3881666bdb96c3b62e274fabfdfd8820c7cb3c49946279c2ab95dbd53)
  w0 := ((0x44329cffbfca2f3d7e80df42aef6de7c5b8ef9a89be3065f1aeae2 * radix256 +
     0x3ac27cbabdfc3792cf6f4521844d4c1f1bdd8020c3a68752bef744e839402cf0) : ℤ)
  w1 := ((0x6c173f52f088692b29c40ad189b9406f814b499a4b33779f90d149 * radix256 +
     0xfffb3da029a2a5e8529e9e466470de33e91ff6880faf32c50e8846b5ad9d427d) : ℤ)
  w2 := ((0x9e59a508df280769419cbd1720a123f1d6b4250753cbead949409e * radix256 +
     0xc8d1be01e0507b19aff1011402a7b4509080d96e6702df14e4e6f0d5589335a6) : ℤ)
  w3 := ((0xbf74861f67309fe816e90b780e485ffe232aba2fa3eebc8c40a12b * radix256 +
     0x7568eb7eaaf8ba6388b89fa71a1526d0499eb53f8b4b31dd9dc7b6bb8095cc14) : ℤ)
  w4 := ((0x44329cffbfc4090637a87e601962a70e1cbd750b60ce901e2f0521 * radix256 +
     0x144e7282060b8e17430d79f9b14d0c01e9d9cbb125adfb696ffa3a7a9777cbc8) : ℤ)
  q := -((0x27e4a25331b84c0aec4ea553368a8684a6df857bf87f33657d99ff * radix256 +
      0xf8019732d4be1af5290d8619c405a2d248bde4611f5e7cd152c6bc8d3baba739) : ℤ)
  nUb := 0x2772c409e43cbe4146faf440ee31e

private lemma cert43_ok : checkFiveDCert cert43 = true := by decide +kernel

private theorem smallK_43_le_620 {n : ℕ} (hn : 43 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 43 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (43 : ℝ) ^ 7 * Real.log 43 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert43 cert43_ok hn hp hn_ub

private def cert44 : FiveDCert where
  k := 44; b := 590; Q := 608; N := 15
  uLo := ((0x10000000001600 * radix256 +
    0x2db800000070d0800001321045000371e430200a593b1229200d66c7b8) * radix256 +
    0xd9f9fbd344614fce46ccca51f87c09f920e9c8e3458f6e606c3f048d0908d14)
  uHi := ((0x10000000001600 * radix256 +
    0x2db800000070d0800001321045000371e430200a593b1229200d66c7b8) * radix256 +
    0xd9f9fbd344614fce46ccca51f87c09f920e9c8e3458f6e606c3f048d0908d19)
  w0 := -((0x289690a4432b1ca863e5a769bfc92b0e92a56285235b88e511a003 * radix256 +
      0xa47979612918644c7c88c2b39da61d3375c6c82f37216d25e25f01718dd45940) : ℤ)
  w1 := -((0x4054a7e8d59a1b3fe62d760afd961701b01d33bde0a5b62b80bb4b * radix256 +
      0x4f52549a0502009c0f8d14c1304cdb7b07add06750412e4b4179139e20cf2dee) : ℤ)
  w2 := -((0x5e3e2512484e8f6b00bf0de73d06671a009dea4efbe65adce7c53a * radix256 +
      0x3d601d14f2c42a350034663a20df0c13a49fc77afa419f34edb14c5bb6eebf4) : ℤ)
  w3 := -((0x71f200f9f0fe1149917da7f940bb79f33f01574e9c762f084670e9 * radix256 +
      0x489b5a7beabc6a0a7cfdaa1e958efa786f6ea0872315c1cc7dd9a66336940ba9) : ℤ)
  w4 := -((0x289690a4432948350eafae56045b6ed9cc90adb6a409da5606125a * radix256 +
      0x3d443365f7f104562c80cc2c97c2a946cca2e4f0bc4f08b5b7e872cea631841c) : ℤ)
  q := ((0x17be174492bb3d5d0b663c0ce05dbbe3a9dd69eaacdb2a6a991b61 * radix256 +
     0xc275ff4ffdfeb687e144bc2c98da237bcc19d2144ba1ef1bc80380effb874008) : ℤ)
  nUb := 0x2e55ff7bf2b5956fd752feb178000

private lemma cert44_ok : checkFiveDCert cert44 = true := by decide +kernel

private theorem smallK_44_le_620 {n : ℕ} (hn : 44 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 44 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (44 : ℝ) ^ 7 * Real.log 44 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert44 cert44_ok hn hp hn_ub

private def cert45 : FiveDCert where
  k := 45; b := 590; Q := 608; N := 15
  uLo := ((0x80000000005a0 * radix256 +
    0x5fa000000078a3200000a7532a8000f67c7da8017a8d06ff02576b094) * radix256 +
    0x395eb9a71339f1cbae148b320bdba96e3dc52a79124e5ae48193b16b333af2fb)
  uHi := ((0x80000000005a0 * radix256 +
    0x5fa000000078a3200000a7532a8000f67c7da8017a8d06ff02576b094) * radix256 +
    0x395eb9a71339f1cbae148b320bdba96e3dc52a79124e5ae48193b16b333af300)
  w0 := -((0x27124de81eb2c0751b217ef8d5e52e56136ab3363a017e382933d7 * radix256 +
      0xeae745aff6a3112c91b64b3b024fcb62442767e31b13e096c70f16c79c3ad6a2) : ℤ)
  w1 := -((0x3ded46fb5c146cb9531cee899bba7f56b7fcfdaab311a7b965a031 * radix256 +
      0x75ad674f02b2bd4110a9fac17365eadf889e7c08d30de69ab54636503ed169cb) : ℤ)
  w2 := -((0x5ab8a1a4d64532e0206ac99272379b838e99591907ee33288eb854 * radix256 +
      0xc9d09d6c18555423d924d50ffe2028c80baa87859542a6c7834926cd4c4a694e) : ℤ)
  w3 := -((0x6db004ad9135a76c47fd107f7bd4fc9ab0a4887330029536e92bff * radix256 +
      0xf37797a2114933627dd6f6f7b5a32dc2ebd5d515d074dcd5efc02a5211803aff) : ℤ)
  w4 := -((0x27124de81eb1defc01b0ad27fc7a8b22947620e139fb06881dec82 * radix256 +
      0xff28dfcda42fed094e848b46d237dc08239059737c70e7113b80555814d01ae1) : ℤ)
  q := ((0x16daf9133d874073201e75ef065d3b8e711b5c40bba821d67e2037 * radix256 +
     0x6768272257e2fdb789e4aecd776aeaa28765f2a16c7af3679e273dae8fdda0d4) : ℤ)
  nUb := 0x363ac9da42a6a9bfa19d5bcb52bf2

private lemma cert45_ok : checkFiveDCert cert45 = true := by decide +kernel

private theorem smallK_45_le_620 {n : ℕ} (hn : 45 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 45 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (45 : ℝ) ^ 7 * Real.log 45 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert45 cert45_ok hn hp hn_ub

private def cert46 : FiveDCert where
  k := 46; b := 595; Q := 613; N := 14
  uLo := ((0x80000000002e00 * radix256 +
    0x18fa000000101a0800000b698b700008973192c006bde266d225747950) * radix256 +
    0x149304a99a3f00c1e277cccd346f60b422737e1aee0fec53831e18fe0e6f9d17)
  uHi := ((0x80000000002e00 * radix256 +
    0x18fa000000101a0800000b698b700008973192c006bde266d225747950) * radix256 +
    0x149304a99a3f00c1e277cccd346f60b422737e1aee0fec53831e18fe0e6f9d1c)
  w0 := ((0x8445036476dff2abe1c176815ccc72735ce6acae1344b2104cdb4cb * radix256 +
     0x923a9e9a0d676596e2e991d6a48ce92848d08844e3100b8fbe46231f61880c97) : ℤ)
  w1 := ((0xd1a46fad733dea685873c167baf763480bc60478b1a3a5ff58b3a73 * radix256 +
     0x9b965e60c7191ec80b6163492f3862c0e977abd93455a7aa5a4c0ce896cdbaae) : ℤ)
  w2 := ((0x1331ed6868bc63fea30b06bd0fe239eda6872c7f1ed17d5722d170e0 * radix256 +
     0xb5c59ff7e49b9b85d7b0296dd915309582996cc564bc5240515cbaed0d2dac8c) : ℤ)
  w3 := ((0x17353e1d90aebc685f97743d12d7e0c43effc68e5aa4a5b6c1c8e461 * radix256 +
     0xce0cf6bebe7c3cce66a0360bcf76056071186795bbd1f01bdbd37521d03ff718) : ℤ)
  w4 := ((0x8445036476de7505a66a83aba1b713f20455c8dbbe19f504745cbaa * radix256 +
     0x7fff5c1d139c983e82918dc12c692c7be4a7d2444fc5e66441e47c128b351b65) : ℤ)
  q := -((0x4d5f6c48fc9f111740871899731adbbc044a4602d9203caa58413f8 * radix256 +
      0x23f2e7e3e88847c79facab26013468bdd4ae3925a8300f8410311bd9ce13cc0) : ℤ)
  nUb := 0x43a904ed0dcf4d733e0e5cec7c314

private lemma cert46_ok : checkFiveDCert cert46 = true := by decide +kernel

private theorem smallK_46_le_620 {n : ℕ} (hn : 46 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 46 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (46 : ℝ) ^ 7 * Real.log 46 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert46 cert46_ok hn hp hn_ub

private def cert47 : FiveDCert where
  k := 47; b := 595; Q := 613; N := 14
  uLo := ((0x40000000000bc0 * radix256 +
    0x3424000000112b3c000006371fb4000263bf6c1c00f53579bc7465567) * radix256 +
    0xecc3866dede05c796956164645ba9c463b6873f9fabe9e2ccfb78d51c8a66bc8)
  uHi := ((0x40000000000bc0 * radix256 +
    0x3424000000112b3c000006371fb4000263bf6c1c00f53579bc7465567) * radix256 +
    0xecc3866dede05c796956164645ba9c463b6873f9fabe9e2ccfb78d51c8a66bcd)
  w0 := -((0x5c70d0ddebd8e0a76a21444fad8161a2de119995615aebf7282e77a * radix256 +
      0xcf1d4ba38522f1f31384fd9253004b2177f172f2d2304c53a8f5896d0c3454ca) : ℤ)
  w1 := -((0x9283d88421d41d8034534ebf512acb7d77037b4f2f74b3d99975a40 * radix256 +
      0x836491fa949ee118ce23faee9bef88e49bc593ff656f70f43b978453d08872a6) : ℤ)
  w2 := -((0xd6a40038cb7b0d0840834c61ea66d728d7497a520b4347751b45ef8 * radix256 +
      0xbc2fa617cfd80c8e44d0213e39e35d97e0d610efe9685cf5693f04dcf65240e7) : ℤ)
  w3 := -((0x10383899048bb972270f33237808a0735872fa18fa4da56b2f42d3ce * radix256 +
      0x13512da5266bec4fbb64328e41503210f01aa6a27849ab525285fa4dac57a663) : ℤ)
  w4 := -((0x5c70d0ddebd85b4a4d52fb865db3d7ff459509e415970e4649e3f2b * radix256 +
      0x589a75566aa5b86ba54e78b264201d660478b84964fa41efdae5a7180ad067e1) : ℤ)
  q := ((0x361307a6361281c27b856a853a2253e96420807c207a4f65f201921 * radix256 +
     0xce169d3270abe887cc7a2cf6175739d6b0e4399ecebd7ade89c1c7de2702515f) : ℤ)
  nUb := 0x4ea717aa9a952f813279369b84668

private lemma cert47_ok : checkFiveDCert cert47 = true := by decide +kernel

private theorem smallK_47_le_620 {n : ℕ} (hn : 47 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 47 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (47 : ℝ) ^ 7 * Real.log 47 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert47 cert47_ok hn hp hn_ub

private def cert48 : FiveDCert where
  k := 48; b := 595; Q := 613; N := 14
  uLo := ((0x20000000000300 * radix256 +
    0x6cc00000001248400000036101580000a9ca34f00022bed8a2b40754) * radix256 +
    0xb439de1595536d3beb32ec19f6bd2bf0dacd7b50c2f1fed3d0876161cd7a3b22)
  uHi := ((0x20000000000300 * radix256 +
    0x6cc00000001248400000036101580000a9ca34f00022bed8a2b40754) * radix256 +
    0xb439de1595536d3beb32ec19f6bd2bf0dacd7b50c2f1fed3d0876161cd7a3b27)
  w0 := ((0x37d54f5a132326b25c6d25d83ba55342316df1282559797c0ae1820 * radix256 +
     0x68dd5566a99ccf296fad3cfe322419b13dffbdbd25de139d5c67dd86bfcf1252) : ℤ)
  w1 := ((0x587e5c3d534fb646fa0bb4e3accfbaee29cf0e883a9e9dbc0175ae7 * radix256 +
     0xda63e241bebec144387b0b7cb588b7021f42444de2d7bb2569df8d96d9f9cf6f) : ℤ)
  w2 := ((0x81a409b952b080edb17a0f4e2463cc472a6339453611d7c2e62358a * radix256 +
     0xc52353d758858cfe549397f55ff46084406fe97d66f5ede50d8b605a7a01cda1) : ℤ)
  w3 := ((0x9cbe64e33111c1940a1d3d88acb88f2a38ace0c718c544edae42dc7 * radix256 +
     0xe4d4ed4e5d53f856c82e8eb0cd7bc584fb5ea54e7a9824f335a4ac47b2ea2839) : ℤ)
  w4 := ((0x37d54f5a1322fe6bead687b918cb9495d87dd2c15962d3c2b4b974e * radix256 +
     0xa48028f3def86a8048d7a1f73dccd243e4bd0aae9d68b7e4069726faa2f8595d) : ℤ)
  q := -((0x20a90ce34033bed036276ef5bc877d654195575e3841f0aeb318547 * radix256 +
      0x39c443c982b7416a9c3f697c863d306ac2649fd899c8a66bf6f5fda7210f4599) : ℤ)
  nUb := 0x5b24491ddfa9cd50d247cf8800000

private lemma cert48_ok : checkFiveDCert cert48 = true := by decide +kernel

private theorem smallK_48_le_620 {n : ℕ} (hn : 48 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 48 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (48 : ℝ) ^ 7 * Real.log 48 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert48 cert48_ok hn hp hn_ub

private def cert49 : FiveDCert where
  k := 49; b := 595; Q := 613; N := 13
  uLo := ((0x100000000000c4 * radix256 +
    0xe2a0000000137154000001d5730200002f0631c48004e925a131c08) * radix256 +
    0x75b5c9aa102eb22c49065b4c59c6bacf3f9680a734dcf079e5dd4017f7792627)
  uHi := ((0x100000000000c4 * radix256 +
    0xe2a0000000137154000001d5730200002f0631c48004e925a131c08) * radix256 +
    0x75b5c9aa102eb22c49065b4c59c6bacf3f9680a734dcf079e5dd4017f779262c)
  w0 := -((0x216201be1563dab9ab6038dc5039cc7a948f3011506bdd12d5790da * radix256 +
      0x52fe2c276da90f9f8f88a969a81c42556c09e7caad9dc89ed6a1bc04fd8c777c) : ℤ)
  w1 := -((0x34e919ae8a3dc6bd025a1ec9054b47c3f242ad11eaf0386ab610793 * radix256 +
      0x8d5d12f832e74ab3ed06bfa7097fcd133640902209f056d8ef2b358dfb2d54e4) : ℤ)
  w2 := -((0x4d83369b0ff5205d85cbb5da9c0ad64be017bfe1236d8aa8afebe09 * radix256 +
      0xb87be59f7d155f69f6ae0546133da0d9a9810dda4a14fd6976a6af45fd67dfa0) : ℤ)
  w3 := -((0x5db7ac9d22f15165a9982eef4c4fa2424919a5eb656bd863e574a48 * radix256 +
      0x93c8be52cc950e77a85670580c73ec6c3263be1971bbea4423e59e5c4301bc86) : ℤ)
  w4 := -((0x216201be1563ceaf5959d781075e9990da6a8f1c0d844106a6a4dff * radix256 +
      0x725a6695959e2eb04e17a84607b195bd0648885c257a0953280ea17d5f627a01) : ℤ)
  q := ((0x138717f074dc1de4f578fa9f0b5c3c12e021bd4309fbb9d7fe7dd5a * radix256 +
     0x283d98dfcdca31558e68512bb0fb95c5783c4b86d8550346cd512690240c780d) : ℤ)
  nUb := 0x694b1d5679b20dea35e5709a73288

private lemma cert49_ok : checkFiveDCert cert49 = true := by decide +kernel

private theorem smallK_49_le_620 {n : ℕ} (hn : 49 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 49 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (49 : ℝ) ^ 7 * Real.log 49 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert49 cert49_ok hn hp hn_ub

private def cert50 : FiveDCert where
  k := 50; b := 600; Q := 618; N := 13
  uLo := ((0x100000000000640 * radix256 +
    0x3afc0000000294d70000001fcb6c3000019fe64c90001627b4c56601) * radix256 +
    0x3781bd33e0c18370039686a9c3116ac0e61a4a9ff565cfb5930b8cd1ffd5ee29)
  uHi := ((0x100000000000640 * radix256 +
    0x3afc0000000294d70000001fcb6c3000019fe64c90001627b4c56601) * radix256 +
    0x3781bd33e0c18370039686a9c3116ac0e61a4a9ff565cfb5930b8cd1ffd5ee2e)
  w0 := -((0x1802cc05493fc8787527decb0d6f39a7b4f282b8251875aa578137a7 * radix256 +
      0x6065c87f95b4f5851f65e6d09c03d1323c80c8a27d24f4570f149bda9ba80d12) : ℤ)
  w1 := -((0x260e715319cfabb2e2d2df327d04d8919e05e7229bd3a154f322436b * radix256 +
      0x9c6b1922cb4baaf35bbb7cefae3b774f8416ad56268cbdb239f5e77d8696fb5) : ℤ)
  w2 := -((0x37c06ba8d4e00b6ecebae331ff345ac1e89fac82c188e50ae280f414 * radix256 +
      0x2052fb9d984bceea859537bb5b525b662e4bf77b8f679b38d5e39257c11cbaa9) : ℤ)
  w3 := -((0x43683d9dc09d5eb0c354339652bf1373c4fc4c6d5840d771540b78dd * radix256 +
      0xfcf826dbb454b9e15bff0e19c67e2dd7520db9f26c3f5eb9ec7cf44e937e5fd3) : ℤ)
  w4 := -((0x1802cc05493fc423f6a4eb3a09c534e6ea2e7338d195d6cf3c3d95ce * radix256 +
      0x1373c960ae8759d6c9322e96860b3ba5ea8d8aa44a7d2ef2345f069dd2727fec) : ℤ)
  q := ((0xe0ba54dd090b1a0a6b7afbfcfaebf25995491678835ea7ff9e137e2 * radix256 +
     0x2f050acea5a67359ef85e26ec21f70132f4eca27d0cbc0dbc7f80a1156431cf4) : ℤ)
  nUb := 0x818e1d8597c117deb7c9d041b7b20

private lemma cert50_ok : checkFiveDCert cert50 = true := by decide +kernel

private theorem smallK_50_le_620 {n : ℕ} (hn : 50 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 50 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (50 : ℝ) ^ 7 * Real.log 50 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert50 cert50_ok hn hp hn_ub

private def cert51 : FiveDCert where
  k := 51; b := 600; Q := 618; N := 13
  uLo := ((0x80000000000198 * radix256 +
    0x7ab800000002bd1580000011332200000072b8f09680031dbe77ac3) * radix256 +
    0x16575899f88e23f5cf39cf61f9b47691f972b4e44059b485d5e9837a764d8df)
  uHi := ((0x80000000000198 * radix256 +
    0x7ab800000002bd1580000011332200000072b8f09680031dbe77ac3) * radix256 +
    0x16575899f88e23f5cf39cf61f9b47691f972b4e44059b485d5e9837a764d8e4)
  w0 := -((0x1191e6ef18a25e209d8e351d83d1343b2f5bd3905cbfe4b65585e49f * radix256 +
      0x12487649f3759bac3aca9cc6fa57adb34c8aa029c34135aec6db21076943f022) : ℤ)
  w1 := -((0x1bd901924184d31f89d6ab4cf203d43b5864772a8cc7128a8ad7194c * radix256 +
      0x829215fa9a07b1fa8d9140e60116203f45da2116f4aa67fac50f0a9216136f87) : ℤ)
  w2 := -((0x28cbce22f894962aea7477ee2aed26045592a73d985cff0aa9783a78 * radix256 +
      0x6ec8ec0751950df8fc33351ab48b4d7f479f5676fcd319ceb453f72041894e07) : ℤ)
  w3 := -((0x315335229f84acbea2f2d57fd412892be3712e31ee7a496541d87233 * radix256 +
      0x23cff95b9e6e0661f22bc44c2533df22e04bced8172d373706d394f08a2dd853) : ℤ)
  w4 := -((0x1191e6ef18a25c8b0bf05fb0f775928459c22193f1b95300c0050de4 * radix256 +
      0x8460ece5925fd215c27beca58e22439a8912c885e150e62112abb42f62294782) : ℤ)
  q := ((0xa471aa328e2c2189af45e27f5753c459f07c2883b3bff7b6987c7ca * radix256 +
     0x1ed79301bb1326694be98de36ce291f32d60992d440d00575e55ef41a36e15ac) : ℤ)
  nUb := 0x94d170fa4e35ac7f539ccbb3a1c0b

private lemma cert51_ok : checkFiveDCert cert51 = true := by decide +kernel

private theorem smallK_51_le_620 {n : ℕ} (hn : 51 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 51 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (51 : ℝ) ^ 7 * Real.log 51 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert51 cert51_ok hn hp hn_ub

private def cert52 : FiveDCert where
  k := 52; b := 600; Q := 618; N := 13
  uLo := ((0x40000000000068 * radix256 +
    0xff2000000002e6ee000000094a511c00001f95d0a580006ff34590) * radix256 +
    0x1801991a7d17dc65fa58a32b888d873ec40708230a01e9a65a8fbf28bc97cc79)
  uHi := ((0x40000000000068 * radix256 +
    0xff2000000002e6ee000000094a511c00001f95d0a580006ff34590) * radix256 +
    0x1801991a7d17dc65fa58a32b888d873ec40708230a01e9a65a8fbf28bc97cc7e)
  w0 := -((0x1515f9211cb9b16c45aaec8972a4f66556e190e993feae4ae3b8fcfc * radix256 +
      0x23f2cd8e87b5831fd3ae4c47ee4d6bda31864a7c6aaedbd98c6dbafe04634472) : ℤ)
  w1 := -((0x216b95c53d375d0d11d6139eba8a12d3e45265bff7fefd6fddb8742d * radix256 +
      0x78f7c74ad1222e443a4800704fc5685c2a333ab9312060302896700d9a267e43) : ℤ)
  w2 := -((0x30f5b49e368c06d576646c16edc61e0077077bd5a9e69035730f8c9c * radix256 +
      0x8457c5505ae1499cc6e3ddae7dcaad53378af6e6994319f1be38a8d54c213a87) : ℤ)
  w3 := -((0x3b3206ca482fd2162c7e137c6f4f0cce1a1062ee500dbe92ba28d09e * radix256 +
      0xf54464274858fff4f3ea8f35fffe820d3bb51723d84bce53e3b7f409238176d6) : ℤ)
  w4 := -((0x1515f9211cb9b078e8a28136f2043ba0417f007de274ca3fcb989ac3 * radix256 +
      0xe0513380748a2f7675848997d69933476038b32ec9fd46ff775f54fdf434b65c) : ℤ)
  q := ((0xc559ca4207ddad7d8cd4ec1baa538ad4424742cf4a6491f3a24a1d3 * radix256 +
     0x24548b5f64c6bb6999d86e4050818c54d372ed3f6446ad72052c35a5dde89ac6) : ℤ)
  nUb := 0xaa7c585b4adf678826b4b2e795000

private lemma cert52_ok : checkFiveDCert cert52 = true := by decide +kernel

private theorem smallK_52_le_620 {n : ℕ} (hn : 52 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 52 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (52 : ℝ) ^ 7 * Real.log 52 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert52 cert52_ok hn hp hn_ub

private def cert53 : FiveDCert where
  k := 53; b := 600; Q := 618; N := 12
  uLo := ((0x2000000000001a * radix256 +
    0x8000000000212000000000312688000000502c046000008ae1d1c80000fad102) * radix256 +
    0x3d801d304003ef54b7a21fcd8a49c4031fa7d08f771512f93a300a6503f3d17)
  uHi := ((0x2000000000001a * radix256 +
    0x8000000000212000000000312688000000502c046000008ae1d1c80000fad102) * radix256 +
    0x3d801d304003ef54b7a21fcd8a49c4031fa7d08f771512f93a300a6503f3d1c)
  w0 := -((0x456d54dd541e782ac60ada988fea56b3f38dd0bf0106ee4c796661d * radix256 +
      0x15e8baf9afdc22d5647847d443562473adb81ef011a56eb70fa1be400110d8ed) : ℤ)
  w1 := -((0x6e0a105ea0560b2a82eec159970a325fcbf0a5ce49333c3047435c0 * radix256 +
      0x3c6c19ecc0cc48606812523b2420a6db1ebf4e292ecd1adc350a55be94030bb8) : ℤ)
  w2 := -((0xa13465d340d765081d0230d125ac543cb59688434318478a6d97d9b * radix256 +
      0xe94904163895fa478c83a64af0bb90acdb6ad2b3dfdf4b938cfbc2a3e7de22f5) : ℤ)
  w3 := -((0xc2e80cb770c61163ff59c7650316cac99016beba292d1d4eadafb0f * radix256 +
      0xc4a20800a7ab71421d0f36b2e11d010235f95feefc8baf1c068d8bf07d9af2a3) : ℤ)
  w4 := -((0x456d54dd541e769a200db3ccb5730f06119f3db76fb257bb016a20c * radix256 +
      0xa604234ad4029f7fd58827efc1ff8db47b62999b5b14aadc442b289b3f85731d) : ℤ)
  q := ((0x289cbb814c37e24b41a8e9c467074ec47b36b53566dcfc37a5f0dc3 * radix256 +
     0x8018ae762107aa7c19965bd8b87b324938abb12d4b6c9591d9f448514a76563f) : ℤ)
  nUb := 0xc2cd9316e21637dddd5ab6a4acc2c

private lemma cert53_ok : checkFiveDCert cert53 = true := by decide +kernel

private theorem smallK_53_le_620 {n : ℕ} (hn : 53 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 53 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (53 : ℝ) ^ 7 * Real.log 53 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert53 cert53_ok hn hp hn_ub

private def cert54 : FiveDCert where
  k := 54; b := 600; Q := 618; N := 12
  uLo := ((0x10000000000006 * radix256 +
    0xc000000000044c40000000033f8d00000002b2e19c0000026199ad28000230c0) * radix256 +
    0xabce5c0213d12df02592044c5af22deaae914ecb3c6c4780a9f264048f0a2a27)
  uHi := ((0x10000000000006 * radix256 +
    0xc000000000044c40000000033f8d00000002b2e19c0000026199ad28000230c0) * radix256 +
    0xabce5c0213d12df02592044c5af22deaae914ecb3c6c4780a9f264048f0a2a2c)
  w0 := -((0x52dbad41896395e23201b6cc6dca16d5a75846e6c0beb8eddea17981 * radix256 +
      0x4376107c3793c60282ae8fa52abc57a76274da54045439c003489ff59caeaf84) : ℤ)
  w1 := -((0x8353b657b386a4c2904019d7d58840a73ee4b046a29869fafb64fd3d * radix256 +
      0x7ba5505a99fe010570a4843918578fd3dc01a5524a1c2a6649cc6035603581f) : ℤ)
  w2 := -((0xc063fcfe7b3e1c395d8969203f1e4c6b613adc2a832400b035121d1b * radix256 +
      0xed186f3050f3424411a3a540b520c03c5d03d594742e44be8c5a308b05177df2) : ℤ)
  w3 := -((0xe89cb489195e210cbc792b0dcc8e10dfbc0e26bf51a99c9f93ebe06b * radix256 +
      0xe375a718e49b2df9d9e2d95f38661072a449e2f0dcbdd6e6bee6f7da54dffb10) : ℤ)
  w4 := -((0x52dbad41896394f31e0b7e1babf48bbff22655cae9271f2ea98c5763 * radix256 +
      0xd43ec0d01837024fa0ec0a7991325c03802420bcecf8cabbcdfab0562c6525fc) : ℤ)
  q := ((0x307809162a233f20baefd40d3bfff66007c8da298bfc7d517ced125d * radix256 +
     0xe5f1f14485094d17b85c9fb0a847e6028c05d97d98e638d32a0a99f65df424e3) : ℤ)
  nUb := 0xecd514511a2bce9be79d52ee960ac

private lemma cert54_ok : checkFiveDCert cert54 = true := by decide +kernel

private theorem smallK_54_le_620 {n : ℕ} (hn : 54 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 54 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (54 : ℝ) ^ 7 * Real.log 54 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert54 cert54_ok hn hp hn_ub

private def cert55 : FiveDCert where
  k := 55; b := 605; Q := 623; N := 12
  uLo := ((0x100000000000037 * radix256 +
    0x11d50000000006dcc700000002e732f70000014de6c67300009c64) * radix256 +
    0x5a27d7004b85b04056e7255500debc0718cc302f9363374c89877408b6d5d035)
  uHi := ((0x100000000000037 * radix256 +
    0x11d50000000006dcc700000002e732f70000014de6c67300009c64) * radix256 +
    0x5a27d7004b85b04056e7255500debc0718cc302f9363374c89877408b6d5d03a)
  w0 := -((0x1b436837427922a358f01c730fe3df6a6c9865da89a10bc995ca92ef5 * radix256 +
      0xcd6d5f8fd031583fc3efca11a6c1f489771cf36a7cb545455f240568829ee751) : ℤ)
  w1 := -((0x2b3619389b053fad58f0620ba89dd6cb77acb118ddad31262c2518bb2 * radix256 +
      0x849b084355cf577939db55220c08a48e3d374ca0c5563f31657cfcc6b76dd983) : ℤ)
  w2 := -((0x3f4dae713c757670c1448fd0b8c511c7c2374572665991ee27a0c1f58 * radix256 +
      0x3fa777148a97ffdd65113c887dd2242f63730918b13fe4f3ea06bacb6238b759) : ℤ)
  w3 := -((0x4c89ac404c90cd666d3b6b22e881f4cdacfce244eb2c6585af8f34de5 * radix256 +
      0xad9d05f2e00900992db1aac2c967c939383b80f00edc5ac3f67be0e112d87fa1) : ℤ)
  w4 := -((0x1b4368374279227c03c82cb8df0a09b0888e53f1d475c391d4b925c45 * radix256 +
      0x28d3b27a9a0f872128ec616f6e0c5bf4f22756b323f0beab7877acd0281e6c4d) : ℤ)
  q := ((0xff2b101588c252184e241e6a677067b743a25166cf0e1a3f62a11d84 * radix256 +
     0x9ce4ae573e8576d768127842e889923ccd697f773b3117846ef915049fb4093f) : ℤ)
  nUb := 0x10d4ac31f45bc9b9c99fa8b91dc0c7

private lemma cert55_ok : checkFiveDCert cert55 = true := by decide +kernel

private theorem smallK_55_le_620 {n : ℕ} (hn : 55 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 55 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (55 : ℝ) ^ 7 * Real.log 55 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert55 cert55_ok hn hp hn_ub

private def cert56 : FiveDCert where
  k := 56; b := 605; Q := 623; N := 12
  uLo := ((0x8000000000000e * radix256 +
    0x24f800000000073de8000000018f377b0000005b4bcb9e000015c) * radix256 +
    0x414096d800559a31d715881589ea5e5a2bc20536f98ea0c659a8d917a2f2021b)
  uHi := ((0x8000000000000e * radix256 +
    0x24f800000000073de8000000018f377b0000005b4bcb9e000015c) * radix256 +
    0x414096d800559a31d715881589ea5e5a2bc20536f98ea0c659a8d917a2f20220)
  w0 := -((0x1f813c869fde6757b47d5649e30adc6d3966dca441b71a7730bb28f90 * radix256 +
      0x743ba2553e2a02d507503baad17fc5e575868b093b1e13af20e422cf79a24fad) : ℤ)
  w1 := -((0x31ef18e8a2cd0392d47ffe228aff4e08c696d84e0741228516b89ca39 * radix256 +
      0xde927df2761269c0e321542701553de2c90dafb0bf6923cce2a4d6165445eb99) : ℤ)
  w2 := -((0x4926e6289789dc786f2113a43abdbb09e7b955abc21e6a1a32d2a46ab * radix256 +
      0xc68c8f35804c4aa2a57ebddd906f434db385d16c1c9ec46994ce5e6232ad0ff7) : ℤ)
  w3 := -((0x5871fb2f13c5acd67e375afe91e8be3f5a857f4fde01b9cb09c03364d * radix256 +
      0x1ee4e9f6767b2c79c22393500b06dbb0917c835098d4c6065f4ea6c03644aff3) : ℤ)
  w4 := -((0x1f813c869fde6740faa6bb7599e7fdcfbebe4593151a9c38bdd3e97a0 * radix256 +
      0x9c7f27a78769ae53456686d586a4ceaecc39144c4d9220bcdefbcadfb53cb16b) : ℤ)
  q := ((0x126ddc6202eea0febfffc7aea7dfe6068cae53020949543fafe489ef0 * radix256 +
     0x9bc1969750d15c46438ea7fd982a5e8dd7b324959aecec60e1554af54fade4d) : ℤ)
  nUb := 0x1317e2382bbbaf8209ed28730f0000

private lemma cert56_ok : checkFiveDCert cert56 = true := by decide +kernel

private theorem smallK_56_le_620 {n : ℕ} (hn : 56 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 56 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (56 : ℝ) ^ 7 * Real.log 56 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert56 cert56_ok hn hp hn_ub

private def cert57 : FiveDCert where
  k := 57; b := 605; Q := 623; N := 11
  uLo := ((0x40000000000003 * radix256 +
    0x9000000000004c980000000007a28d00000000d62c3600000018ec4e20e00003) * radix256 +
    0x608601a600060d0771f2fd50c654264be413fddda05014374d44954ebfc4e4e)
  uHi := ((0x40000000000003 * radix256 +
    0x9000000000004c980000000007a28d00000000d62c3600000018ec4e20e00003) * radix256 +
    0x608601a600060d0771f2fd50c654264be413fddda05014374d44954ebfc4e53)
  w0 := ((0x1f9f4ea5aa8d493cd2b9e919a765b158ca9afa71e832a7ee7a43d3b81 * radix256 +
     0x976616d12f46c195202db2622dee63fb4a298dfd6d2fd2cc6b35cc9aec1eba39) : ℤ)
  w1 := ((0x321ec2246aa2771260c8e31fdd3d4587d872947758d6ce3496b8426bb * radix256 +
     0x190c58cf9af15e36baf06465989b69853d3e4650e7d1a318f433032bebe8ef05) : ℤ)
  w2 := ((0x496cb8a48087cb0ea2ba22ff4851e04746ee899c0bdb9fd27d12ed67d * radix256 +
     0xd3d218777462e502d5e66c166de0930c6146e4564d1ed0db1c738ca8bfa14d3e) : ℤ)
  w3 := ((0x58c6668ae1083008f9b5f6d8604b435fac819ce2c0bf61c20e643d78a * radix256 +
     0x221e28d44439186b9e2f0761a12174a7df3ac321f0985e496afc995a858579d2) : ℤ)
  w4 := ((0x1f9f4ea5aa8d49316af61909d8ffbeb596328cf5c2b37066b7b6324be * radix256 +
     0x9b8b996e569e22d72923e2b00bce81e438c6bcc1dc1ea92313886d889fb728ee) : ℤ)
  q := -((0x127f737ec01530450bdf6810f3af1f784542416a9e278206cc9e9b6a8 * radix256 +
      0x60d6ef257e5e9c5abd2dfa7b268fedde3bdf23d833feb02e6424250f3014176b) : ℤ)
  nUb := 0x159c979beb2ac67a3f32556f12ed06

private lemma cert57_ok : checkFiveDCert cert57 = true := by decide +kernel

private theorem smallK_57_le_620 {n : ℕ} (hn : 57 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 57 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (57 : ℝ) ^ 7 * Real.log 57 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert57 cert57_ok hn hp hn_ub

private def cert58 : FiveDCert where
  k := 58; b := 605; Q := 623; N := 11
  uLo := ((0x20000000000000 * radix256 +
    0xe8000000000009e9800000000080ac60000000072c28b20000006cb1f4740000) * radix256 +
    0x6b53b9a8230006d431f6f1c0e071dc7a307ad5138dd046d10d4033ba38d2d32)
  uHi := ((0x20000000000000 * radix256 +
    0xe8000000000009e9800000000080ac60000000072c28b20000006cb1f4740000) * radix256 +
    0x6b53b9a8230006d431f6f1c0e071dc7a307ad5138dd046d10d4033ba38d2d37)
  w0 := ((0x176910d1ddce96bac07bee33b40b42e9d1241c73a2a8589507f973901 * radix256 +
     0x7a7af01ea72eb25738df392f567736094627261f2494aaa625c734b08bdcc98d) : ℤ)
  w1 := ((0x251ac8ce9a6fe060b18eb864e590f2f59b890b9ffdce6f25db92e738b * radix256 +
     0x3e99a8fedcbfd943c5f315084cdfcb85b0422569ae92a002e2e584791cf09e18) : ℤ)
  w2 := ((0x365b77b6839b4888ba3b0e121e8f82b94efe8e7a9e4bd66b351fe6c4a * radix256 +
     0x72f945dcfc62a8313bf84b85f1c1d0918836b518fe7e686dd0e750aea748a493) : ℤ)
  w3 := ((0x41b8a9997121ff88fc77c40be52ca500839414e1a8d982aa2657032b6 * radix256 +
     0xacd6fe9a9d86a9479221cdf6e082feb86b36c2ecb91f0d893ecac0e02f007d0e) : ℤ)
  w4 := ((0x176910d1ddce96b687b69cf33998b3c701d538b2d51492aa72bda1482 * radix256 +
     0xef6181afe1d5227cfe9d73dd8361f4c5b996b5174e7734b8fed2d7724d7f8b4) : ℤ)
  q := -((0xdb1b7fcbca14a90f3faca8bd1c7ab90eefe3ba84f863b79fef49c931 * radix256 +
      0x4f1f6115e8388901a5b64c250475d0c4f3355f738a4fde67f1dee170035a3e8b) : ℤ)
  nUb := 0x1868db8adf25b9f9031e2ce9506474

private lemma cert58_ok : checkFiveDCert cert58 = true := by decide +kernel

private theorem smallK_58_le_620 {n : ℕ} (hn : 58 + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat 58 n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (58 : ℝ) ^ 7 * Real.log 58 ^ 3) : n ≤ 620 :=
  smallK_le_620_of_fiveDCert cert58 cert58_ok hn hp hn_ub

/-- For $37 \le k \le 58$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_37_to_58_le_620 {k n : ℕ} (hk_lo : 37 ≤ k) (hk_hi : k ≤ 58) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 := by
  interval_cases k
  · exact smallK_37_le_620 hn hp hn_ub
  · exact smallK_38_le_620 hn hp hn_ub
  · exact smallK_39_le_620 hn hp hn_ub
  · exact smallK_40_le_620 hn hp hn_ub
  · exact smallK_41_le_620 hn hp hn_ub
  · exact smallK_42_le_620 hn hp hn_ub
  · exact smallK_43_le_620 hn hp hn_ub
  · exact smallK_44_le_620 hn hp hn_ub
  · exact smallK_45_le_620 hn hp hn_ub
  · exact smallK_46_le_620 hn hp hn_ub
  · exact smallK_47_le_620 hn hp hn_ub
  · exact smallK_48_le_620 hn hp hn_ub
  · exact smallK_49_le_620 hn hp hn_ub
  · exact smallK_50_le_620 hn hp hn_ub
  · exact smallK_51_le_620 hn hp hn_ub
  · exact smallK_52_le_620 hn hp hn_ub
  · exact smallK_53_le_620 hn hp hn_ub
  · exact smallK_54_le_620 hn hp hn_ub
  · exact smallK_55_le_620 hn hp hn_ub
  · exact smallK_56_le_620 hn hp hn_ub
  · exact smallK_57_le_620 hn hp hn_ub
  · exact smallK_58_le_620 hn hp hn_ub

end Papers.arxiv_2311_13047
