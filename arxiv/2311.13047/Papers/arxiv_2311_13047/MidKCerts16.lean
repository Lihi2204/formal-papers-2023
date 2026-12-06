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
import Papers.arxiv_2311_13047.SmallKBatch
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $509 \le k \le 538$

Verifies 5-dimensional inhomogeneous LLL certificates for $509 \le k \le 538$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_509_538 : List FiveDCert := [
  { k := 509, b := 725, Q := 743, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x47df1f79682f62bf7 * radix256 +
           0xc0d7d62b65183909f60c7ce0d55644918daffd841b246ec7a2951cc1900d58aa) * radix256 +
         0x1963a00763a604e61598cfce91cd8269c66bfce2a31106b3298c7f3f57cacde7) : ℤ),
    w1 :=
      (((0x71e9eb7f9d756fd3d * radix256 +
           0x4327fd0eb822dd6dc9d3d589049f82e1973dd888a870823be789d95c66675e6f) * radix256 +
         0x66a167172521b7da467c80d562d7522997e1ae76cc053c9b909165fe2f924c68) : ℤ),
    w2 :=
      (((0xa6e170c3f7e26b083 * radix256 +
           0xcec15f46cd9b93f4f63ca76667d98fd284b1cf4e7c6ba90783a5868de1424ef) * radix256 +
         0x5369dc13766e8cc90f22ca6053b6c1d647887fe709b1c4188021e36723bb5d39) : ℤ),
    w3 :=
      (((0xc9c4de4d2734b99c3 * radix256 +
           0xbece2ce2e33f895d1440053ba4c8e13477ed0d8d47d23bc0e13c7c6ad11a01a0) * radix256 +
         0xfa67a8685760b57a20f59496487beb5f483afaa925ecfdf9940789dca8645452) : ℤ),
    w4 :=
      (((0x47df1f79682f62bf7 * radix256 +
           0xc0d7d62b65183909f60c7ce0d55644918daffd841b246ec7a2951cc1900d58aa) * radix256 +
         0x1963a00763a604e61598cfce91cd8269c66bfce2a31106993d77cc262b34e253) : ℤ),
    q :=
      -(((0x2a0acc0635460d145 * radix256 +
            0x825026e3530aa463d3c758a82f493e50098ddb048d4c137444f4bc9ad65a05c5) * radix256 +
          0x4d3dc70fc17bb2f430e3b106d109cfbfd175b19428f469364ffcb33c6b29be16) : ℤ),
    nUb := (0x14f8021768853f7a5d816fcd57ea1ebd47b0 : ℤ) },
  { k := 510, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a629788975a3ada9ce7b) : ℤ),
    w1 :=
      -(((0x487c6c66fca7877b9 * radix256 +
            0x694289cd3809a040f78c0a8669f3b14a7bbdf9f7a80c00cd36f2cc7555fe2c58) * radix256 +
          0x6b4fde908ab999921ea37ef69c92d685f882e7bede4c406fa533fec593a3396f) : ℤ),
    w2 :=
      -(((0x6a30ab42d0fea6428 * radix256 +
            0x87c376e74e72070d4970bae07a837d33a635eafc891b97c33045f06fe4b55716) * radix256 +
          0xfe68d85f7bedd55b7f1c29852489380a512eefba86774f16a9e35b15f311f70) : ℤ),
    w3 :=
      -(((0x8063f2f40b74e5874 * radix256 +
            0xc65c750ab3e04571f1cb19d653f41a38422353a957ba9f5b8acbceef6588d004) * radix256 +
          0x91fbb2e8b94ea755cdc40bca4d565109c948d3d6b5048b3718f93c83a5eb0c58) : ℤ),
    w4 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a62139305acb99b8c243) : ℤ),
    q :=
      (((0x1ac09fafaac129878 * radix256 +
           0xdbd0add30ac063bae872b7e7b87caa641d6d812b5398feb9ad0a7a917947e75e) * radix256 +
         0xbeea4cca4960f7367711a533e04ce2fbe024b94676bbaaa121b36fa171a7fb57) : ℤ),
    nUb := (0x1542449ba771fb516843fc5782e2cda68800 : ℤ) },
  { k := 511, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a629788975a3ada9ce7b) : ℤ),
    w1 :=
      -(((0x487c6c66fca7877b9 * radix256 +
            0x694289cd3809a040f78c0a8669f3b14a7bbdf9f7a80c00cd36f2cc7555fe2c58) * radix256 +
          0x6b4fde908ab999921ea37ef69c92d685f882e7bede4c406fa533fec593a3396f) : ℤ),
    w2 :=
      -(((0x6a30ab42d0fea6428 * radix256 +
            0x87c376e74e72070d4970bae07a837d33a635eafc891b97c33045f06fe4b55716) * radix256 +
          0xfe68d85f7bedd55b7f1c29852489380a512eefba86774f16a9e35b15f311f70) : ℤ),
    w3 :=
      -(((0x8063f2f40b74e5874 * radix256 +
            0xc65c750ab3e04571f1cb19d653f41a38422353a957ba9f5b8acbceef6588d004) * radix256 +
          0x91fbb2e8b94ea755cdc40bca4d565109c948d3d6b5048b3718f93c83a5eb0c58) : ℤ),
    w4 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a62558dce837a3b1485f) : ℤ),
    q :=
      (((0x1ac09fafaac129878 * radix256 +
           0xdbd0add30ac063bae872b7e7b87caa641d6d812b5398feb9ad0a7a917947e75e) * radix256 +
         0xbeea4cca4960f7367711a533e04ce2fbe024b94676bba277c6db89cdb5c93941) : ℤ),
    nUb := (0x158d681926042dd356c840cb3e3cbd5fdd10 : ℤ) },
  { k := 512, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a629788975a3ada9ce7b) : ℤ),
    w1 :=
      -(((0x487c6c66fca7877b9 * radix256 +
            0x694289cd3809a040f78c0a8669f3b14a7bbdf9f7a80c00cd36f2cc7555fe2c58) * radix256 +
          0x6b4fde908ab999921ea37ef69c92d685f882e7bede4c406fa533fec593a3396f) : ℤ),
    w2 :=
      -(((0x6a30ab42d0fea6428 * radix256 +
            0x87c376e74e72070d4970bae07a837d33a635eafc891b97c33045f06fe4b55716) * radix256 +
          0xfe68d85f7bedd55b7f1c29852489380a512eefba86774f16a9e35b15f311f70) : ℤ),
    w3 :=
      -(((0x8063f2f40b74e5874 * radix256 +
            0xc65c750ab3e04571f1cb19d653f41a38422353a957ba9f5b8acbceef6588d004) * radix256 +
          0x91fbb2e8b94ea755cdc40bca4d565109c948d3d6b5048b3718f93c83a5eb0c58) : ℤ),
    w4 :=
      -(((0x2dbbccb751e65df40 * radix256 +
            0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
          0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a62768b32eeda8ad8b6d) : ℤ),
    q :=
      (((0x1ac09fafaac129878 * radix256 +
           0xdbd0add30ac063bae872b7e7b87caa641d6d812b5398feb9ad0a7a917947e75e) * radix256 +
         0xbeea4cca4960f7367711a533e04ce2fbe024b94676bb9e610999502dd2dd9529) : ℤ),
    nUb := (0x16c5be8d4198a74162f5bc00000000000000 : ℤ) },
  { k := 513, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x2dbbccb751e65df40 * radix256 +
           0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
         0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a629788975a3ada9ce7b) : ℤ),
    w1 :=
      (((0x487c6c66fca7877b9 * radix256 +
           0x694289cd3809a040f78c0a8669f3b14a7bbdf9f7a80c00cd36f2cc7555fe2c58) * radix256 +
         0x6b4fde908ab999921ea37ef69c92d685f882e7bede4c406fa533fec593a3396f) : ℤ),
    w2 :=
      (((0x6a30ab42d0fea6428 * radix256 +
           0x87c376e74e72070d4970bae07a837d33a635eafc891b97c33045f06fe4b55716) * radix256 +
         0xfe68d85f7bedd55b7f1c29852489380a512eefba86774f16a9e35b15f311f70) : ℤ),
    w3 :=
      (((0x8063f2f40b74e5874 * radix256 +
           0xc65c750ab3e04571f1cb19d653f41a38422353a957ba9f5b8acbceef6588d004) * radix256 +
         0x91fbb2e8b94ea755cdc40bca4d565109c948d3d6b5048b3718f93c83a5eb0c58) : ℤ),
    w4 :=
      (((0x2dbbccb751e65df40 * radix256 +
           0x8d71dbfa2d493c860f19529eb17706e65e5078cc5473021389e851e3dcb644f9) * radix256 +
         0xac6591c64158a25ba791d9c2bc45f38a185e2e786790a628709e5248ab2bacf4) : ℤ),
    q :=
      -(((0x1ac09fafaac129878 * radix256 +
            0xdbd0add30ac063bae872b7e7b87caa641d6d812b5398feb9ad0a7a917947e75e) * radix256 +
          0xbeea4cca4960f7367711a533e04ce2fbe024b94676bb9c54a30d1002dee9a195) : ℤ),
    nUb := (0x1715ea9a2b6505030c5708010ef571d9067c : ℤ) },
  { k := 514, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3126a820a3edb9e56 * radix256 +
            0x8fc31d209dfb3a703af34c8f5f9e0e5adfc7d23a7772b3af3dc23dd0641f9889) * radix256 +
          0xad97a5c861e46b2eee8ef4296c1d11ee22b16c1e085b90e89ff8d3acfb46ad19) : ℤ),
    w1 :=
      -(((0x4de70a02cadae0809 * radix256 +
            0x45e729e6a3268c77afae313884a3c7c17857f3084b1f530e04a7227837a80e31) * radix256 +
          0x598abb60bd7c922a0ca1d4340568c75a4b301e9f4a6989a1845ad7e60a5fdaeb) : ℤ),
    w2 :=
      -(((0x72200632bbaf651dc * radix256 +
            0x8ededecc76805838c3d95930140a37f68e855e69d76b43e10b81236d6c2b723a) * radix256 +
          0x8307e8a0d619332a9f8d60059cf1ebc217158d4a0b9957c2cf14d3761e25074) : ℤ),
    w3 :=
      -(((0x89fbfbbd19e9384ab * radix256 +
            0xc9f539308edd6703632c0834b7cccbaee5857d802ffb2ca42cca943d73280b24) * radix256 +
          0x2542371ae86d366f5181cb6659191b2c10115171952272fa41bca546b90f8601) : ℤ),
    w4 :=
      -(((0x3126a820a3edb9e56 * radix256 +
            0x8fc31d209dfb3a703af34c8f5f9e0e5adfc7d23a7772b3af3dc23dd0641f9889) * radix256 +
          0xad97a5c861e46b2eee8ef4296c1d11ee22b16c1e085b90e81226f43126cc06b3) : ℤ),
    q :=
      (((0x1cc061e226ed269b2 * radix256 +
           0xb6240cc6052b520774bae4a92505b966989020cdd3ac9f5ec6e4e4a7d38875a7) * radix256 +
         0xabf315985b9826fb1e12e00a994bb56c287eb281420df9d458db06b8bd926d05) : ℤ),
    nUb := (0x1767081be7ef6ac24dc13eeb14dbd28719bc : ℤ) },
  { k := 515, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1631535a0b7ecd788 * radix256 +
            0x4b8df6f3299cc61c852b3c91975e15ab0b67873a6c5ac02a9e2dfe000ae7d567) * radix256 +
          0x5de8e92285e4d9c501a5a51d52bcbefe625e1ec361b0d7cb392f5af270e7d3a2) : ℤ),
    w1 :=
      -(((0x232cb02200ffe4180 * radix256 +
            0x477fbabf3b34909f1f6f76345f23a1c3696a18f5b834cc43a64a9b7998b83eb5) * radix256 +
          0xb5680b4f365b5f8231dc8d5400bbe5e1b54a2ce3a22b75f1c83f0b96759eaa45) : ℤ),
    w2 :=
      -(((0x3387a1279076f3567 * radix256 +
            0x6711f498be623c9cd128031be3e418d42a4a8c7e9b7875b547cdc3b471340f63) * radix256 +
          0x5da68cf26e422ff06f1ce40ccf8808207949c2654207ad0d7c18b277c6786fc) : ℤ),
    w3 :=
      -(((0x3e4d7f536a11b2d35 * radix256 +
            0x6bd0007a2ae0a709213842daf9e44a6d956386ce4fad7bc8c588719eeb2f9606) * radix256 +
          0xa8be65a52d321dca6b00cdba03cdc1d7ce335be54882701ac521396751538aa8) : ℤ),
    w4 :=
      -(((0x1631535a0b7ecd788 * radix256 +
            0x4b8df6f3299cc61c852b3c91975e15ab0b67873a6c5ac02a9e2dfe000ae7d567) * radix256 +
          0x5de8e92285e4d9c501a5a51d52bcbefe625e1ec361b0d7cb192aef5c649a7935) : ℤ),
    q :=
      (((0xcfb5cc7f581169f7 * radix256 +
           0xfbf1c3cc1197ca829a4439a2c7c58c185e0291bb4bda0c19081c9d798dd0694e) * radix256 +
         0x577f222cb07685bd3036e836adff26e352ec0e20407a9e66ad3f2475fcf49796) : ℤ),
    nUb := (0x17b9196f481d1e23017ceea2c62cd7e66cab : ℤ) },
  { k := 516, b := 725, Q := 743, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x43bcaef0fdd85def9 * radix256 +
           0x84cee8e29619c3563d2b4ac14ed2ef8c3348b37f18b6eb26a1dd40ad8726061b) * radix256 +
         0x8e706513be450c01815d9837b49fcc2ca94596734018a13b19424fe1965ec640) : ℤ),
    w1 :=
      (((0x6b5c5536f7bfdf764 * radix256 +
           0x17d1ea5cd63be551bf0a2edc63175ef1fcb1f48a581ad9143747dd40b56907a6) * radix256 +
         0x25f7fe29e8c561d3baa03f25aa3ee3eebdd3fa571fc684872ecf81ee24df038b) : ℤ),
    w2 :=
      (((0x9d47d1e4411d8f4cf * radix256 +
           0x8ab86ce7349571bf1d88f603d1279f41c1ef2eb3a1a3b4030a089302f168e46a) * radix256 +
         0x2f2b395b772f2a2c5b9122270dd8c9640f9315cdbc07d88a74d4e45fa6b444ab) : ℤ),
    w3 :=
      (((0xbe2973ea6dafd79ff * radix256 +
           0xbb0db68f98fbe00de7e7e593ce9908246bbfe02a40fb3b9d7b00118b26ca0c9f) * radix256 +
         0x1c866375b73d8e8bbe5a0837653f562d91c3e54293e498e25f2199aeaae6312a) : ℤ),
    w4 :=
      (((0x43bcaef0fdd85def9 * radix256 +
           0x84cee8e29619c3563d2b4ac14ed2ef8c3348b37f18b6eb26a1dd40ad8726061b) * radix256 +
         0x8e706513be450c01815d9837b49fcc2ca94596734018a13ae865a730c5fafd6f) : ℤ),
    q :=
      -(((0x279fa645f9e78186a * radix256 +
            0x9303017a402221fb81dee41b14446f65c969410b3f63eded956a9c932e43018a) * radix256 +
          0x978799162a8055d23942a6edf59f17c2148e63e3dfade3ae204e577eb162d8a7) : ℤ),
    nUb := (0x180c20f5d672d4df6f5b2b2b98fe2d03de00 : ℤ) },
  { k := 517, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x188ff99865b4cc4a89 * radix256 +
           0x6d66a9de4cfd477bff250b78cd69c506e86388d0807e8b69059f31c3b1988308) * radix256 +
         0xdc062437cb785dcae2b090c9bbed5f5780752db550dc67f55010c3a020e85dab) : ℤ),
    w1 :=
      (((0x26ee345d7ac51b2473 * radix256 +
           0xd5eca8dedd94f84a1a5355dd8a4aae0d4badc65eeac423d3c8f18689465b73f8) * radix256 +
         0x98a59b7bd2cebd39b1dd1fcedc5d73a6a0f3beb140a66d267eee998d2e320246) : ℤ),
    w2 :=
      (((0x390839cc0d54ce539b * radix256 +
           0xd124ad5e7330c2cf2a305cb1d60ee5209ee77bdcf9769aa1480444d47d3c74b5) * radix256 +
         0xf2936b3a7128189ae9663552639575ff9bd14ed066ed968716bc20c05849854c) : ℤ),
    w3 :=
      (((0x44f493d7fd9763e304 * radix256 +
           0x7d63e8d28311b2c83944d04072bc06061263dd4f3d27121324d839a70fee8bfc) * radix256 +
         0xe9f74e86c37651e96440b5a4caf138054d94584aeb19fc7dce8c3e88989c3e0f) : ℤ),
    w4 :=
      (((0x188ff99865b4cc4a89 * radix256 +
           0x6d66a9de4cfd477bff250b78cd69c506e86388d0807e8b69059f31c3b1988308) * radix256 +
         0xdc062437cb785dcae2b090c9bbed5f5780752db550dc67f4c2523e2cab2361e0) : ℤ),
    q :=
      -(((0xe5e3ac515104ed9ea * radix256 +
            0x6885ff009097b0ce1b2e4a64bce0e906634a3d8e6a45986ac35254c594c2f0ef) * radix256 +
          0xbc9f774407565f6ecf2c8f052070144f207e90fbefca064e25e4cb61d14e84b8) : ℤ),
    nUb := (0x18602115de2798260d770242465bca69696d : ℤ) },
  { k := 518, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x9f1b95a8bd9f6a107 * radix256 +
           0x35e4ab5dd688389cbd2289d965a6776de63b7e4c781e26c57092a9b25a3eb704) * radix256 +
         0x7425507b83dd36f40a5930e745d2401b99f0c384aad2de4fd00331534e35f2e6) : ℤ),
    w1 :=
      (((0xfc2e08c1096841464 * radix256 +
           0xa9edb47b57fe62c01b00e53fca23d0280d70c7ff964bf9e24b60b85b6eea5b8d) * radix256 +
         0xf0cb7f855b3e407e003b4cd00b0bd0a7acd4d5c2564c932d4f94e8c66d039e3d) : ℤ),
    w2 :=
      (((0x1716fcf867f6186b5a * radix256 +
           0x8b7fc17d2029f05d1b0f5f58ac5093a402422d44272f05ad40d4f11626c35592) * radix256 +
         0x4e4094e0ec421e8698506af2bd36e531c24d24a207146179f06014d16bf53b80) : ℤ),
    w3 :=
      (((0x1beac03b809a110041 * radix256 +
           0x568c9b4aac9cef4adcb4990764e44f3acdb7605652af0ae17fc2a1ff02ab9faa) * radix256 +
         0x553ac7b04d006e1813f82c589a059b2886f176dfef62530e0a30bb898fde2c39) : ℤ),
    w4 :=
      (((0x9f1b95a8bd9f6a107 * radix256 +
           0x35e4ab5dd688389cbd2289d965a6776de63b7e4c781e26c57092a9b25a3eb704) * radix256 +
         0x7425507b83dd36f40a5930e745d2401b99f0c384aad2de4fb351c9295f966939) : ℤ),
    q :=
      -(((0x5d1273184bc8d735d * radix256 +
            0x7409091d81762a235dde5b66647d58ba273549b31e2dd31cdace0ea914aba489) * radix256 +
          0x7ca62f09d7610989f5e21be8c539908c12e4123dab79b5174b9733ea1e29fe27) : ℤ),
    nUb := (0x18b51c3a723eb3cd9d77ca914f2c8b4bd114 : ℤ) },
  { k := 519, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5911e59c7d2ed11da * radix256 +
           0xc6c9d01209a1540551262ba9a368d8adf280ee08d9f478d02de8d609ee88f1bf) * radix256 +
         0x324a9120cd2cbb0acb90d7e7eb00c79e19c2ae43fd7ee85ddcb91e3d81331c19) : ℤ),
    w1 :=
      (((0x8d2c26ccc55628c5c * radix256 +
           0x22270e4b7da13084192cac147dac17a7525982e7a199a1287bc2e2c22817aa5e) * radix256 +
         0x71591408d5022eb18fc2c34ffaf28089a16a35505813e8aad243d463a5729da9) : ℤ),
    w2 :=
      (((0xced05d756efba2cce * radix256 +
           0x40bd4bc033791b0c16ece8b293abdcd273d4ed972f0ef44c351377d5ce0761d0) * radix256 +
         0x2303cba2c4fbc3d4608c419cea3946ce9b9b6dcfb72da289c04427d77a967df0) : ℤ),
    w3 :=
      (((0xfa0d047e07333db0d * radix256 +
           0x3c58e527d6158d8a4253a64aacbe35022060e38aa0a26d73c88736e6e9b7c6) * radix256 +
         0x68e480815f7a23f6496764fc9a8d4ed9479c11dad0baec29f76f98e4209a8695) : ℤ),
    w4 :=
      (((0x5911e59c7d2ed11da * radix256 +
           0xc6c9d01209a1540551262ba9a368d8adf280ee08d9f478d02de8d609ee88f1bf) * radix256 +
         0x324a9120cd2cbb0acb90d7e7eb00c79e19c2ae43fd7ee85dd4b11b4d723c0ff3) : ℤ),
    q :=
      -(((0x341a4130482757a81 * radix256 +
            0x5b5d3e3973ffdc7ec806806ada433ef95fd894dec7a528584dda0cb8398eb89f) * radix256 +
          0x3f0e82e807d573a6c431eb680ff1b8eb87a7870c5a95005d2b0b4ea4582e0641) : ℤ),
    nUb := (0x190b14d374a8b4e0508348765f5aae320b41 : ℤ) },
  { k := 520, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5911e59c7d2ed11da * radix256 +
           0xc6c9d01209a1540551262ba9a368d8adf280ee08d9f478d02de8d609ee88f1bf) * radix256 +
         0x324a9120cd2cbb0acb90d7e7eb00c79e19c2ae43fd7ee85ddcb91e3d81331c19) : ℤ),
    w1 :=
      (((0x8d2c26ccc55628c5c * radix256 +
           0x22270e4b7da13084192cac147dac17a7525982e7a199a1287bc2e2c22817aa5e) * radix256 +
         0x71591408d5022eb18fc2c34ffaf28089a16a35505813e8aad243d463a5729da9) : ℤ),
    w2 :=
      (((0xced05d756efba2cce * radix256 +
           0x40bd4bc033791b0c16ece8b293abdcd273d4ed972f0ef44c351377d5ce0761d0) * radix256 +
         0x2303cba2c4fbc3d4608c419cea3946ce9b9b6dcfb72da289c04427d77a967df0) : ℤ),
    w3 :=
      (((0xfa0d047e07333db0d * radix256 +
           0x3c58e527d6158d8a4253a64aacbe35022060e38aa0a26d73c88736e6e9b7c6) * radix256 +
         0x68e480815f7a23f6496764fc9a8d4ed9479c11dad0baec29f76f98e4209a8695) : ℤ),
    w4 :=
      (((0x5911e59c7d2ed11da * radix256 +
           0xc6c9d01209a1540551262ba9a368d8adf280ee08d9f478d02de8d609ee88f1bf) * radix256 +
         0x324a9120cd2cbb0acb90d7e7eb00c79e19c2ae43fd7ee85dd8b51cc579b79606) : ℤ),
    q :=
      -(((0x341a4130482757a81 * radix256 +
            0x5b5d3e3973ffdc7ec806806ada433ef95fd894dec7a528584dda0cb8398eb89f) * radix256 +
          0x3f0e82e807d573a6c431eb680ff1b8eb87a7870c5a950055144f03dd45b249fc) : ℤ),
    nUb := (0x19620d559d6b7afe9c0ea24f69f9efaf0000 : ℤ) },
  { k := 521, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x34902263f4d62d029 * radix256 +
            0x379d615706905c02118d3b07d3c41977f1956b3e61aeb85e033d2fd18c0dfeda) * radix256 +
          0x42255d69243466162f0c2ff4af4a7c5a90629b6e45e20db7270f0c1a8ef18242) : ℤ),
    w1 :=
      -(((0x534f77e47899a303a * radix256 +
            0x2a1ba5eff0129625174759b1845d1280bcf9b37457068c116c5ab313ac71c9de) * radix256 +
          0x4055cc0491c78fe170138a34b0b471248073726bc9540b4d1e90ecd8f199f0ea) : ℤ),
    w2 :=
      -(((0x7a0c2d26688c70c51 * radix256 +
            0x35009db8cf4f5745692bc986ea11cb24596b6c73d70b1ab001b1da394eb1fb94) * radix256 +
          0x5992168830e8f734c320562a30866f165f71b75e0cb08ab03742e017a6607f22) : ℤ),
    w3 :=
      -(((0x9390251c6a92de186 * radix256 +
            0xa35c156dcca78a20c09492bcfba98df3a2178e253f0f64434e4ee1edc08abb4c) * radix256 +
          0xfe82809b580147ab90febe0597ceefeb59169908547382b69c90890b541b24a1) : ℤ),
    w4 :=
      -(((0x34902263f4d62d029 * radix256 +
            0x379d615706905c02118d3b07d3c41977f1956b3e61aeb85e033d2fd18c0dfeda) * radix256 +
          0x42255d69243466162f0c2ff4af4a7c5a90629b6e45e20db725dfb7b5ebcf53fc) : ℤ),
    q :=
      (((0x1ebf558083c376010 * radix256 +
           0xf27e4498e9823a2305ba1ea9b098f908cb644835f557d3b3691d83422063cb03) * radix256 +
         0xfe306e9b6d9329cb41075a400169f4c9f010d6fd8371fd985e10dca3913e2f25) : ℤ),
    nUb := (0x19ba083a81d1601a69bd1e465924edc62284 : ℤ) },
  { k := 522, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0xf3a7d7ac8741d063 * radix256 +
           0x4a157d3c6f08cf9c07ed1012a90424247f927bbe3b79bd73a4bd71f6c76288bd) * radix256 +
         0xf3a58114cd5a05fa8cea1c1561d89760cc88d3f9a17e1f2a91cb37a010b387f4) : ℤ),
    w1 :=
      (((0x1822f5f0bef58db0a * radix256 +
           0xea202deeacb673802f84c1b03beff63548915015ef5fc770a02b8b74fb0a659) * radix256 +
         0x6843bc5fff5c6ba66979923d2335696c60796fa5a78e0454022834370d2967db) : ℤ),
    w2 :=
      (((0x235c0389939e05eda * radix256 +
           0x91dcff53af9cb6df27d8cf38460587dd95de13043bc29716020c423e82566609) * radix256 +
         0xc2e4a715c7f3b5ab75d74200b4a3d2551082c27f9f3ee9fe8b811c04bb81d5e5) : ℤ),
    w3 :=
      (((0x2ac0720de63c14004 * radix256 +
           0x99eed9cc30f39bfe6370e40a39ba988f489c616314040fe24fa873d623f947fb) * radix256 +
         0x4e8594a5a7c06766adfcec99c4030624697c37751e2fdd4c73831aa8fdad7931) : ℤ),
    w4 :=
      (((0xf3a7d7ac8741d063 * radix256 +
           0x4a157d3c6f08cf9c07ed1012a90424247f927bbe3b79bd73a4bd71f6c76288bd) * radix256 +
         0xf3a58114cd5a05fa8cea1c1561d89760cc88d3f9a17e1f2a919f46f5dea20652) : ℤ),
    q :=
      -(((0x8e87875f68170aa6 * radix256 +
            0xc48c85a27bc2979bfb0b3c085abadb3ed4f69943237c3f03654546c0884e1d9b) * radix256 +
          0x749e3b4b320265abdc8f7627c15cd20b93f09bac060fe529c98f30be9f54b06c) : ℤ),
    nUb := (0x1a1308009b9f7a0b4c7ba3922c4b8293720c : ℤ) },
  { k := 523, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x363a6ad34db4f57e4 * radix256 +
           0x4ddf8b2d933b5e95179ef2012b5f247a4c14d122337792b521649ffe06cd50e5) * radix256 +
         0xee85e29dee55b7e635846fc8b7ebbe5c07ed05ee72fa36172e8316e91d239de) : ℤ),
    w1 :=
      (((0x55f31c5e9f9d8756a * radix256 +
           0x8385151f130f08f346abd4b9e87631aacfadf4b9d690e4fbf0e45079b1cb9947) * radix256 +
         0x91c22caa7da61b760a9abf3be71a0d1000c26e864bf4a3cf763cbff901cbbbfe) : ℤ),
    w2 :=
      (((0x7de9f98772b1490c6 * radix256 +
           0x5af5991303f5e17fa53847a5cde1cdeb1cdab6e581fb87c541820e87983da25a) * radix256 +
         0x904a3f55616a872ee9a73dbc3a64fd3df628db96cebe502f01f857ba3c3d0a34) : ℤ),
    w3 :=
      (((0x983cdf5c28905d24b * radix256 +
           0x6e61990ca01527228232ab1a907f984f21298af1390755acc4d7959b58f09a62) * radix256 +
         0x86c16003196837e4d043fd873e3be26158fe0c678d0cf53c4544f36964772273) : ℤ),
    w4 :=
      (((0x363a6ad34db4f57e4 * radix256 +
           0x4ddf8b2d933b5e95179ef2012b5f247a4c14d122337792b521649ffe06cd50e5) * radix256 +
         0xee85e29dee55b7e635846fc8b7ebbe5c07ed05ee72fa3617299f5565bbeeaca) : ℤ),
    q :=
      -(((0x1fb8b18b51e891d86 * radix256 +
            0x35a589f17fd3aa5e2f0ce2b8bd170d3083992397a3195246cf7fb07baafe4862) * radix256 +
          0x82d9ce809ec0bff7a742783f5b9b512a40439e2764c5006ea272c7c86b3f0223) : ℤ),
    nUb := (0x1a6d0f2b5052f97c6507f9245fabc4cf6e25 : ℤ) },
  { k := 524, b := 725, Q := 743, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x795588172d13e003c * radix256 +
           0x6ffc602d5072efd90f9234cda304c6f3da76b6764e3c16ba76f3037080fe8848) * radix256 +
         0x8a60ff29069314adb3552863ddee4996ad1087764ddd0d819241b0752e41f24) : ℤ),
    w1 :=
      (((0xc04f5ce0e6ec72414 * radix256 +
           0xa25c5d7d121472fd76d730276bed5185efea0545ff52405b982c29588b2e9bc1) * radix256 +
         0xf2139491b58f14bae4b2a2f943fc1390702fb2d140165d1023a9dca935a5c1a7) : ℤ),
    w2 :=
      (((0x119baa49524438d0c0 * radix256 +
           0x66196facd8792c9a65c524f5b8d0e83721688a4c80d73d3cee5d3fd31fe6e81b) * radix256 +
         0x43402f89b70097cb860ef25dc54afa5442986bb0f0e05e88c344913e6e80f399) : ℤ),
    w3 :=
      (((0x154a0be5ece519b797 * radix256 +
           0x54c3f04f3c5b7bf665513d9b3d2617999ddf4d70171169cf98f134e80b716567) * radix256 +
         0x75e1d990488a44bb581f4f40f40e864558441d19136c217c955184831546eeda) : ℤ),
    w4 :=
      (((0x795588172d13e003c * radix256 +
           0x6ffc602d5072efd90f9234cda304c6f3da76b6764e3c16ba76f3037080fe8848) * radix256 +
         0x8a60ff29069314adb3552863ddee4996ad1087764ddd0d818cc94deab8b9eb3) : ℤ),
    q :=
      -(((0x46f9d4c9b9d8923d8 * radix256 +
            0x325ffd4fc1a183246744fb59c8e88a9215734ecfb11629a1213925e80a301379) * radix256 +
          0xe96d849f2525e370097d5073061d2ef7055eaa59db388c38bce023cee56f5e1d) : ℤ),
    nUb := (0x1ac82042f865a9b4a012bbb977af5cc78a00 : ℤ) },
  { k := 525, b := 725, Q := 743, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x11944884ff3e45052 * radix256 +
           0xbfedb0a6b4156c892f85cf5a05c1ca49bcd7e34a8fa68997155120791b612afd) * radix256 +
         0xfc75ae8ac81591a7054f739d9ccfc1f3af3e4039ac7db43ff042b715f2276480) : ℤ),
    w1 :=
      (((0x1bdcc7bdd639b7cd4 * radix256 +
           0x81f1d27ee9a06d591c7111826c7d109658840e306bbb828a5da1e90977c9e380) * radix256 +
         0x1f83d834475f97e0375fff8d0a2d96852480986a6eef336cd200bb6e844860b) : ℤ),
    w2 :=
      (((0x28d1558ce85b10e81 * radix256 +
           0x738bc1208eac0423345d08c66efdc35a44090986faa5007998bf61b9154128ad) * radix256 +
         0x631d9d4c9bbbe1e938ee0d1c18c6a4d1cabed07beb1a15d257ae563f80fccc99) : ℤ),
    w3 :=
      (((0x3159e4754f4746d08 * radix256 +
           0xbbdcf56265b60a4b65f5e0ae574e4a2335ac8b388305614e900eddfaee625f54) * radix256 +
         0x34ac0fc139c6f9dba4628501106f4ac62cb06aa0430d8394dc3e97a1af02486e) : ℤ),
    w4 :=
      (((0x11944884ff3e45052 * radix256 +
           0xbfedb0a6b4156c892f85cf5a05c1ca49bcd7e34a8fa68997155120791b612afd) * radix256 +
         0xfc75ae8ac81591a7054f739d9ccfc1f3af3e4039ac7db43ff03c5ff39e459cc6) : ℤ),
    q :=
      -(((0xa487f38d6fb72c81 * radix256 +
            0xc20421d8358b00cfeceb422866bb464c9bac2ae5dc14f8f34850c8905c68b882) * radix256 +
          0x5828ef87c6067d6fe268c5b33d31774a309c94cfa713ef6e9cf3ab6e314e7f6) : ℤ),
    nUb := (0x1b243dd4e69994b9f82b05438ae6dc63aabf : ℤ) },
  { k := 526, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x11944884ff3e45052 * radix256 +
            0xbfedb0a6b4156c892f85cf5a05c1ca49bcd7e34a8fa68997155120791b612afd) * radix256 +
          0xfc75ae8ac81591a7054f739d9ccfc1f3af3e4039ac7db43ff042b715f2276480) : ℤ),
    w1 :=
      -(((0x1bdcc7bdd639b7cd4 * radix256 +
            0x81f1d27ee9a06d591c7111826c7d109658840e306bbb828a5da1e90977c9e380) * radix256 +
          0x1f83d834475f97e0375fff8d0a2d96852480986a6eef336cd200bb6e844860b) : ℤ),
    w2 :=
      -(((0x28d1558ce85b10e81 * radix256 +
            0x738bc1208eac0423345d08c66efdc35a44090986faa5007998bf61b9154128ad) * radix256 +
          0x631d9d4c9bbbe1e938ee0d1c18c6a4d1cabed07beb1a15d257ae563f80fccc99) : ℤ),
    w3 :=
      -(((0x3159e4754f4746d08 * radix256 +
            0xbbdcf56265b60a4b65f5e0ae574e4a2335ac8b388305614e900eddfaee625f54) * radix256 +
          0x34ac0fc139c6f9dba4628501106f4ac62cb06aa0430d8394dc3e97a1af02486e) : ℤ),
    w4 :=
      -(((0x11944884ff3e45052 * radix256 +
            0xbfedb0a6b4156c892f85cf5a05c1ca49bcd7e34a8fa68997155120791b612afd) * radix256 +
          0xfc75ae8ac81591a7054f739d9ccfc1f3af3e4039ac7db43ff03f8b84c83680a3) : ℤ),
    q :=
      (((0xa487f38d6fb72c81 * radix256 +
           0xc20421d8358b00cfeceb422866bb464c9bac2ae5dc14f8f34850c8905c68b882) * radix256 +
         0x5828ef87c6067d6fe268c5b33d31774a309c94cfa713ef6e359733d1689e89d) : ℤ),
    nUb := (0x1b816a736f4bcf5065a2bfa5a55cc8d13c64 : ℤ) },
  { k := 527, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x70e13534123ebc3c1 * radix256 +
           0xea0f2a5ca454e7b4bc1155d2f8f9c21801abe1f81880594f8d6459f49a09e914) * radix256 +
         0xe8b62af0455f055a144b1746cd9ba3cf6ddda5aba0a86aec11159800beb67583) : ℤ),
    w1 :=
      (((0xb2e8fda3b88278846 * radix256 +
           0x58c83ee3c66d65e96c6279e5e8432ffcdf0ec87b47fcaf7da24759de8e61d925) * radix256 +
         0x172be5a8b725c6a45df8595c2fcaf9ebd604f6fe756e932bd9778d4cbe8764a3) : ℤ),
    w2 :=
      (((0x106193d1c64eae80e4 * radix256 +
           0xfedb353ab3868a2262a67d7f3d5f62c83fa9add2dbee47bf43b831ef3705e17a) * radix256 +
         0x7ef7521c126aae6c5ba2ecc41f17cb360af8f94c719319843b806959c12afd41) : ℤ),
    w3 :=
      (((0x13ce4b7f7b51b9af78 * radix256 +
           0xe6f73f3d3e04b19524b6d1cab92fdae1412e02ca3947a495dce4fb8aaccc41a9) * radix256 +
         0xc3864089243428ee3eed6ea2fb43db1f6b2fc168d9c38b62225a3d6160b95826) : ℤ),
    w4 :=
      (((0x70e13534123ebc3c1 * radix256 +
           0xea0f2a5ca454e7b4bc1155d2f8f9c21801abe1f81880594f8d6459f49a09e914) * radix256 +
         0xe8b62af0455f055a144b1746cd9ba3cf6ddda5aba0a86aec110b6a630299c15c) : ℤ),
    q :=
      -(((0x4207c86fa643bc484 * radix256 +
            0x6eb9148722187e34b0512412ef496de4dd62e6832f7c562e14e2ffe9f457f010) * radix256 +
          0x2e75bab871c6c14a49ad4215622f561c68275152d4c6283fdd3e1d3cdd4f7c63) : ℤ),
    nUb := (0x1bdfa8b5efce7055269a9cb6dffa046c6952 : ℤ) },
  { k := 528, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x72429b18bf437e904 * radix256 +
           0x72cba47205abaebb21184de4f7209d29317a3ee26912887b3825d67b99fde283) * radix256 +
         0xe96cba179cef79b5c45688e5fb62351de61307ba3a24c78492a419f437258eb7) : ℤ),
    w1 :=
      (((0xb5191d071e21540fe * radix256 +
           0x67efc308e7ea6dab6ae2349e3b7ae97c6731a21f8d04dc8c18247df584834069) * radix256 +
         0x460d0254af394fe902dc2be20e37a84ea7696204962883bfec13abe86a99733f) : ℤ),
    w2 :=
      (((0x1094dcdb2a4e2fbbf2 * radix256 +
           0xca5c80c604aafee45d4e000ad93fe6d937c8e6d6ccda808139917dfa0e2749e8) * radix256 +
         0xa795f868566a64f711f448262d6c1daf7478894bb8bf8507388f12cefe325cc0) : ℤ),
    w3 :=
      (((0x140c4d51158e9038b3 * radix256 +
           0x27ad0bb08647e5d132288a5d689a2ac2d74c8fa4bfdb28c735c62a6133e6dc18) * radix256 +
         0x7967cf3165650550c4314f770ba58707e77a7b13881a747a83b3d1e53193563) : ℤ),
    w4 :=
      (((0x72429b18bf437e904 * radix256 +
           0x72cba47205abaebb21184de4f7209d29317a3ee26912887b3825d67b99fde283) * radix256 +
         0xe96cba179cef79b5c45688e5fb62351de61307ba3a24c784929ef336955c17fc) : ℤ),
    q :=
      -(((0x42d681ee5eddd57f9 * radix256 +
            0xf5241e96e23ebef049c9e6b9445a4c5335b7633d23f25410dffea779ea855de5) * radix256 +
          0x5ca0483d1249d6333e85a2fc12d57330c1565a4a5c03bc3b640374021422b12e) : ℤ),
    nUb := (0x1c3efb38d5c9b6f70964ad8406b547800000 : ℤ) },
  { k := 529, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x198b41fa3ca5fc7d8 * radix256 +
           0x5923fcfc661ed35432f1ce9471e9a4ad76f7e1793a7cf1592e52c30ca9e6283a) * radix256 +
         0x9e2ee35e5fe034aecdda57ccf28d35b07c6f318a1e0ca40b1f5c2b628ad09d17) : ℤ),
    w1 :=
      (((0x287c7a704b7621722 * radix256 +
           0xcf509e3853ecdd36f2dbe1dedf3364291d49259fdc0d5349ddd4a57e61543e67) * radix256 +
         0xfc833a54f04a9ec7e756d9732e188e8d200972520df558f11452417f924c772e) : ℤ),
    w2 :=
      (((0x3b4fafaccb2557cf4 * radix256 +
           0x2d5eb1ae2823d4517d7b60b1a57d4ab613676d7706680d470a05f1f18ee6719f) * radix256 +
         0x2b9c60eb101829209a86f21a8dda1d634451f870004c94fccf60150be64c9943) : ℤ),
    w3 :=
      (((0x47b60471aea55e922 * radix256 +
           0x21d51b1d83cf1fa0c8cb26f378dfcedfc713e42f483ae75868c744102f499ae5) * radix256 +
         0xe771db207a7ae6fa6538d1333079d4fd1ea07948f5160241a0c923cfd6849d1a) : ℤ),
    w4 :=
      (((0x198b41fa3ca5fc7d8 * radix256 +
           0x5923fcfc661ed35432f1ce9471e9a4ad76f7e1793a7cf1592e52c30ca9e6283a) * radix256 +
         0x9e2ee35e5fe034aecdda57ccf28d35b07c6f318a1e0ca40b1f5b97f9ec697965) : ℤ),
    q :=
      -(((0xef138760ed024f4a * radix256 +
            0x762ca13bedce09e2bfea134a6d49bf7ba6514426a19061f0af81e271b76e162d) * radix256 +
          0x5e5456f6906a6a19197c81a63b8b58dca39a40c7efe8b4e5f62559583e569ef4) : ℤ),
    nUb := (0x1c9f649da6a4634c636c92c6a847567492d8 : ℤ) },
  { k := 530, b := 725, Q := 743, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x2222d438d43dee6a1 * radix256 +
           0x168a14c662872c848d4415cecedcb339c940d14e41da7df1a9f3df6e2f2d3dff) * radix256 +
         0xbeb778bd4fdff9df5d486b343997cc06b7fe26fce02833c0001990ba5ba8746c) : ℤ),
    w1 :=
      (((0x361ab75c5748f01ce * radix256 +
           0xf959b538ac4fcdbb26587a33d6cb5936551d1d7cccc94ad4e20ef36ca7c18844) * radix256 +
         0x6db05b2272b6383691e041d991d04321c260bb462e13e2bf8887441472e667e0) : ℤ),
    w2 :=
      (((0x4f42eebbcfaf6d821 * radix256 +
           0x9c1ffe709b5fa7414078f514eff277483014c09335c897032870e767367cf771) * radix256 +
         0xe780d2f6dbf0898b176e6fd515ea064561d5f67363bf259cf9cba6e8af84f718) : ℤ),
    w3 :=
      (((0x5fd4fe9d10791f3c3 * radix256 +
           0x2176a6556e7cd845a25e456b2306006a98390a9e086d5bda841711c13829668c) * radix256 +
         0x9634f4a329f019cce3fa7ea96a03152aa01870511cd28fe5111dc208e35106aa) : ℤ),
    w4 :=
      (((0x2222d438d43dee6a1 * radix256 +
           0x168a14c662872c848d4415cecedcb339c940d14e41da7df1a9f3df6e2f2d3dff) * radix256 +
         0xbeb778bd4fdff9df5d486b343997cc06b7fe26fce02833c000192e3b6d733033) : ℤ),
    q :=
      -(((0x13f7e323830b01b2d * radix256 +
            0xe2cfa07249c8a1369914646507eea5fc8bdc4c2e8aeecce3381b13fe78944a44) * radix256 +
          0xaef8e26522d63e573497d6a55838771b0a6294494debaeff8938b8506b08e79c) : ℤ),
    nUb := (0x1d00e78b06f344c75ed440886a1da4075ddc : ℤ) },
  { k := 531, b := 725, Q := 743, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x55f48d552893fd6a7 * radix256 +
            0x82eb34adcdf4d5a24188f2c88e942595ae5a3948d7138cab4501a60f02fc76b) * radix256 +
          0x49d0b86a8dee5c4f96654ddaad47dcd079391212e91f6a48702aeaaabb76bf38) : ℤ),
    w1 :=
      -(((0x883c63d0076d7b86b * radix256 +
            0x7a501c86510380f07b06dd4eb5d8125439a2c93726e72f254e95904936ec3378) * radix256 +
          0xebc78ea7cec79e97d1bdad632345bcfbe49719a646bf49a6b2892d318028ded9) : ℤ),
    w2 :=
      -(((0xc794fcd959cd7c8e3 * radix256 +
            0x5fb38013a3e410eea839a41fc01940134230757e49a01b643d8f3f2d0fe076d) * radix256 +
          0x2abc4ae4be52cec10aca9f4782e95b595d2770dd2a1a19046f11aad89dd7047f) : ℤ),
    w3 :=
      -(((0xf14e966c62a8d3d1c * radix256 +
            0x846c57ac71f25db84e79f24490e5bc1fe3fb91c06a79390c1b3c88a3f6680c55) * radix256 +
          0x980428feb7971a8d0c5ef71b555388d1394761d785ef6d3afbb019d497d4ddcf) : ℤ),
    w4 :=
      -(((0x55f48d552893fd6a7 * radix256 +
            0x82eb34adcdf4d5a24188f2c88e942595ae5a3948d7138cab4501a60f02fc76b) * radix256 +
          0x49d0b86a8dee5c4f96654ddaad47dcd079391212e91f6a48702a6ea8dfc62077) : ℤ),
    q :=
      (((0x3247d67aded97e1c4 * radix256 +
           0x7221693b7424339656ee4e222ceecffadebd25a29975f65a9a4575e846bc6c0d) * radix256 +
         0xa1f6d63d40d942483b585f8875fde02b6b5e07935d9fdf5e435e5907c8c4a232) : ℤ),
    nUb := (0x1d6386acc1f0020948f44ee97b450e217e03 : ℤ) },
  { k := 532, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x7ce5a6f9ab58a7bd6 * radix256 +
           0x2d4554a0d5b61071ef9a6e9cd616e68e4a119452b553f8cb523b5e52e6f2841) * radix256 +
         0x7e5d18270d8591c3ae71945b427c3b356e9eb019ede6c0b934393a2f194a0f34) : ℤ),
    w1 :=
      (((0xc5f50a31d44921b5e * radix256 +
           0xa70cb9938e2f781dc3721e9537706e7656db97c4931c4896cec889305a9507bc) * radix256 +
         0xe3ba62ea5e105ee2977d107890da3c410e1f5a86f5db14ea83ba55300678ac5d) : ℤ),
    w2 :=
      (((0x12200857dab7a7a0e2 * radix256 +
           0xcf0cd5297bd793de70cdcd5dffc732440470dee87b3dde1d6a182b859dc8838d) * radix256 +
         0x20ef39b8d95139f043b71aa6ecc28d4df94bdc58011c21b6ce1cafd86c53fec9) : ℤ),
    w3 :=
      (((0x15ea163d7d6e7a0ff0 * radix256 +
           0xd3d51fc72ad417185ed6a0b829ed84054eb1cdb97b486ace89234c7b85fd57f6) * radix256 +
         0x5c9fec34590736fc5499d91f17fa99617280689832cf2374674eb5cc554cb357) : ℤ),
    w4 :=
      (((0x7ce5a6f9ab58a7bd6 * radix256 +
           0x2d4554a0d5b61071ef9a6e9cd616e68e4a119452b553f8cb523b5e52e6f2841) * radix256 +
         0x7e5d18270d8591c3ae71945b427c3b356e9eb019ede6c0b93438e016fbe89f0f) : ℤ),
    q :=
      -(((0x490f633828f079f88 * radix256 +
            0xa438644980d41716a47877ab6a0f000d723a7e7f67c7090a19a4d34b2c25df7b) * radix256 +
          0x655d4ac3508acd1ee90b7c1d4e5e010b9f80aa6d07f45431503b82e5b71da461) : ℤ),
    nUb := (0x1dc744b3d0f71d958beed201010663e80600 : ℤ) },
  { k := 533, b := 725, Q := 743, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x612b527fb43a7540 * radix256 +
            0xdbd12bfccde0c97db58142b5cfad8ea5b21a26a0eb8aedf82de8f54a8ac677cf) * radix256 +
          0x83e8b380201499f4c1d4348ca7f3067e01bc62869ba8f8d2bd5503a05be6f519) : ℤ),
    w1 :=
      -(((0x9a0273f65084e5a9 * radix256 +
            0x38f24fb1b556e1a04ea6413b9e6736180eacbe5925f2c6911dbb290acf7fd446) * radix256 +
          0x89d033a8a63ea2847727e8774e4eea8b4551e1b667734f2bb9ad804f24906c) : ℤ),
    w2 :=
      -(((0xe19eb5aa24ed90f4 * radix256 +
            0x48d5e31a07572ae9ba564723a39a7b94ab4081aebb161f1376e656282881338f) * radix256 +
          0x3082e9810298f388fe10b46ad8ed8468f63fc2b294cb90a39fda928bff0e1c1e) : ℤ),
    w3 :=
      -(((0x110c9dbbf485f7fb7 * radix256 +
            0xfa20b710275e42f0c09ccfb9ac5beaed11b8c632bfd34e7731d3e224677ef515) * radix256 +
          0x8523f985a9c2d8c2c11b60314f264cb50203f5e89ea62724eaf9d5d3f7c8b256) : ℤ),
    w4 :=
      -(((0x612b527fb43a7540 * radix256 +
            0xdbd12bfccde0c97db58142b5cfad8ea5b21a26a0eb8aedf82de8f54a8ac677cf) * radix256 +
          0x83e8b380201499f4c1d4348ca7f3067e01bc62869ba8f8d2bd55016f9de2cb0f) : ℤ),
    q :=
      (((0x38d721769c4a7068 * radix256 +
           0x5d2123b4e77618229924fe85ceb9a7725c9297b83a67d898efd233c044b95c76) * radix256 +
         0x7ca11cb38891a4adc2a2f35bcf5b486c8988ef5b1abe7a7c6e69343f2bdf6ab8) : ℤ),
    nUb := (0x1e2c2456630d3ae4fd83b2ce57ee639d7c4d : ℤ) },
  { k := 534, b := 725, Q := 743, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x33341ef416b521fec * radix256 +
            0x947f16ddb92ed30af360a18762a5b3730fc73eb94ff53583782402a6c6544713) * radix256 +
          0xe041a14b36c3c883636415048fe64c2fea146d401426d6ff1fe1eb49b590e52a) : ℤ),
    w1 :=
      -(((0x5127e14e431c4854a * radix256 +
            0x3518898664505651dc3e95a3b2c16c276d3476281e37896fb1f411e43b428ec3) * radix256 +
          0x7c6bf072256fcdd4713225b2a76384267620caab3ef6b041cebd77a012235a57) : ℤ),
    w2 :=
      -(((0x76e41d3d4f106f6bf * radix256 +
            0x665d254b42f7ede20a99c248549d58b94078bbabcfad4c4f9fc33717e2e5775e) * radix256 +
          0x7b3b62797d5311d66f5e088db1edb884c920503bbd875bc2d396a2de5dd8e29a) : ℤ),
    w3 :=
      -(((0x8fbf25d3adf7e687d * radix256 +
            0x69bc0e2654474ccb3a03cf2c7a17a6435ce8832e5dca12576b780b90f025bbb9) * radix256 +
          0xae859410a7bd6c54e6c4b1a92989c06745c0e6e9ab25cc45ea125ecf46db7124) : ℤ),
    w4 :=
      -(((0x33341ef416b521fec * radix256 +
            0x947f16ddb92ed30af360a18762a5b3730fc73eb94ff53583782402a6c6544713) * radix256 +
          0xe041a14b36c3c883636415048fe64c2fea146d401426d6ff1fe1e20dd4e49356) : ℤ),
    q :=
      (((0x1df3c25a2c672655d * radix256 +
           0xa09972a8ab218346e8ddf41c501bb8b45d6d376ece4253ec39d00f3d74ee47af) * radix256 +
         0x9c2a4f26eeac05510dce10ae177d37f68c0c5d6b2acfd942aeeeb9b14d1dbbcc) : ℤ),
    nUb := (0x1e92284fe46ba75a2d55833203fadeed4e34 : ℤ) },
  { k := 535, b := 725, Q := 743, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x33341ef416b521fec * radix256 +
           0x947f16ddb92ed30af360a18762a5b3730fc73eb94ff53583782402a6c6544713) * radix256 +
         0xe041a14b36c3c883636415048fe64c2fea146d401426d6ff1fe1eb49b590e52a) : ℤ),
    w1 :=
      (((0x5127e14e431c4854a * radix256 +
           0x3518898664505651dc3e95a3b2c16c276d3476281e37896fb1f411e43b428ec3) * radix256 +
         0x7c6bf072256fcdd4713225b2a76384267620caab3ef6b041cebd77a012235a57) : ℤ),
    w2 :=
      (((0x76e41d3d4f106f6bf * radix256 +
           0x665d254b42f7ede20a99c248549d58b94078bbabcfad4c4f9fc33717e2e5775e) * radix256 +
         0x7b3b62797d5311d66f5e088db1edb884c920503bbd875bc2d396a2de5dd8e29a) : ℤ),
    w3 :=
      (((0x8fbf25d3adf7e687d * radix256 +
           0x69bc0e2654474ccb3a03cf2c7a17a6435ce8832e5dca12576b780b90f025bbb9) * radix256 +
         0xae859410a7bd6c54e6c4b1a92989c06745c0e6e9ab25cc45ea125ecf46db7124) : ℤ),
    w4 :=
      (((0x33341ef416b521fec * radix256 +
           0x947f16ddb92ed30af360a18762a5b3730fc73eb94ff53583782402a6c6544713) * radix256 +
         0xe041a14b36c3c883636415048fe64c2fea146d401426d6ff1fe1e6abc53abc40) : ℤ),
    q :=
      -(((0x1df3c25a2c672655d * radix256 +
            0xa09972a8ab218346e8ddf41c501bb8b45d6d376ece4253ec39d00f3d74ee47af) * radix256 +
          0x9c2a4f26eeac05510dce10ae177d37f68c0c5d6b2acfd942aee527a1c52e4166) : ℤ),
    nUb := (0x1ef9536106142a975ccdc6e52aa6b439c3b6 : ℤ) },
  { k := 536, b := 725, Q := 743, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x582d32ff0d9f53584 * radix256 +
            0xe6de42f9c682b30f980efe22c6d2eaed7f9499fc7a538ebb655182198657bbb8) * radix256 +
          0x62d80ecaee83d8484905142b0bd4db0470bab333baf68ec79a174781160fee7b) : ℤ),
    w1 :=
      -(((0x8bc1ac9c4fd3be04f * radix256 +
            0x1e709920c7ea53420906ba448e27d4ed028fb4d1bc1fa7f54ef38bc131157b1d) * radix256 +
          0x3b118c2c90863bbfdc866dba83386e7dbc27f950f2a68f74831e133559770e03) : ℤ),
    w2 :=
      -(((0xccbd586db465ee75b * radix256 +
            0xe3aa7476b6f4a3b089b3731fa3e7b5c2b4688541b8e006f0f696007035ed9464) * radix256 +
          0x2bd37de5f15e1c76335cf2501eebac8c9de876ff365d3a3b09a42215ed37628e) : ℤ),
    w3 :=
      -(((0xf78afb5d536195a29 * radix256 +
            0xcf4156ebd2f41b1b02acc7bfc644ad5335237603a1ee4da8487848e7cb68c477) * radix256 +
          0xb012ecf461f95aed9e0a766d2147c50395d63782d25c4661c897d3a0069f21fd) : ℤ),
    w4 :=
      -(((0x582d32ff0d9f53584 * radix256 +
            0xe6de42f9c682b30f980efe22c6d2eaed7f9499fc7a538ebb655182198657bbb8) * radix256 +
          0x62d80ecaee83d8484905142b0bd4db0470bab333baf68ec79a174387641f30ed) : ℤ),
    q :=
      (((0x3394799d42346aaca * radix256 +
           0x379256270167a03270f7bc21c754e9ff82fb1ad541cc1939e9a209a7aabdbf64) * radix256 +
         0xd8397d61a20263779381598f776393794b6d461d37b000ace90f153a3442468d) : ℤ),
    nUb := (0x1f61a84fc56c21b6cacfab66718e4b850000 : ℤ) },
  { k := 537, b := 725, Q := 743, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x4221d5c9453395920 * radix256 +
           0x2c6890fe80847066509c3b665f1b6ccf26ee83713ca606a4cb116e6e5a35fa87) * radix256 +
         0x2b483e1513668ae595789ce4b05f40e45f1fef98de118aa43ad7eee0fd511dc4) : ℤ),
    w1 :=
      (((0x68d1275e2bbc2515f * radix256 +
           0x2c5a78810c5b7e32f2bb2e1bf1a826e5e464d1c66cabb7ea20df9e0e733a4e59) * radix256 +
         0x2aac862d98f8208c30fe40f72ae3c1684561f2bb98aec2e9f64ce5d18eac80eb) : ℤ),
    w2 :=
      (((0x998ddc19a0c68e4df * radix256 +
           0x817bda9d536a7a3f509a141304faa4d6c4315562a2d7470b1ad23754157e52d8) * radix256 +
         0x998d34cbffd3c115a766dcb0e1c5ceb5a5e417b7e37ce49749f6e55a25e26726) : ℤ),
    w3 :=
      (((0xb9a80e4fbee24e0d8 * radix256 +
           0xc852c3a3baceed405f6e19cf8af23137c2b3c3080bd58b0ed8dc71ce7ebb3199) * radix256 +
         0x5b2fd0f2c1ba91a5bf594fa98dbf26045cd8e56199b502da2b9dcf40eae9f05b) : ℤ),
    w4 :=
      (((0x4221d5c9453395920 * radix256 +
           0x2c6890fe80847066509c3b665f1b6ccf26ee83713ca606a4cb116e6e5a35fa87) * radix256 +
         0x2b483e1513668ae595789ce4b05f40e45f1fef98de118aa43ad7ed635af5d4dd) : ℤ),
    q :=
      -(((0x26af5194e6888f83e * radix256 +
            0xfff1e7828bd70dcca21ef2b5928cba16bd764e553005b14555ce2fa0190453d1) * radix256 +
          0xff644818859195a69b85a4127a848083e6420322ba9d3845bb7813ffa8025046) : ℤ),
    nUb := (0x1fcb29e773dee8e5fd6828d31c66458d9a59 : ℤ) },
  { k := 538, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x3916ae3cdead80860a * radix256 +
            0xb017b1f09f7cac5baebd1e21dbcd596e5c21b97610961d8e86c55e43e2e0c36b) * radix256 +
          0xb41e55cf6c95222a61f8796bc4699f411bf22dba20f38f855b7983e9f14f550b) : ℤ),
    w1 :=
      -(((0x5a7bb88235d78ca98a * radix256 +
            0xff0caa90320035ec0c701f40723c431daf7e14c0596766b54c16efe663e75a37) * radix256 +
          0x161edfd199e3008c4f2ebb2299348cdd876d7e3e388984a7870f5bf17da0ed73) : ℤ),
    w2 :=
      -(((0x848e3cce29a49335b5 * radix256 +
            0x7c688a0c2cbddade31c4e9d31b366c84ae282749e11be239dc54fb946226b72d) * radix256 +
          0x52fdd55f663b4dba1a8761eddea58cbe29e27a2df8f09350ba7a02237b01aeb3) : ℤ),
    w3 :=
      -(((0xa0449876c831969a3c * radix256 +
            0x1d90de2da24b74d0fdba9c98f54f313cdc66de38b938b0bb265ca6d0b0f73f88) * radix256 +
          0xc1a8bfae3e17a188d5e099c773ae42f4fe7c0479fffe76605f81417d20204509) : ℤ),
    w4 :=
      -(((0x3916ae3cdead80860a * radix256 +
            0xb017b1f09f7cac5baebd1e21dbcd596e5c21b97610961d8e86c55e43e2e0c36b) * radix256 +
          0xb41e55cf6c95222a61f8796bc4699f411bf22dba20f38f855b79799e60701b18) : ℤ),
    q :=
      (((0x21650a45572a0c2380 * radix256 +
           0x4ef4f89f928389905db3011e966ee9af535c5b4a48d14926c55191a2810696cb) * radix256 +
         0x62008a022d4dde61ed3641b6d4caed9c6b7b50841795f5222bab62d05a132f34) : ℤ),
    nUb := (0x2035daf8be8796e4b3aa85a344fe0bb75b2c : ℤ) }
]

private lemma certs_509_538_ok :
    checkFiveDBatch 509 538 certs_509_538 = true := by
  decide +kernel

/-- For $509 \le k \le 538$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_509_to_538_le_620 {k n : ℕ} (hk_lo : 509 ≤ k) (hk_hi : k ≤ 538)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 509 538 certs_509_538
    certs_509_538_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
