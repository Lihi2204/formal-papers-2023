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
# Certified 5D LLL Bounds ($n \le 620$) for $539 \le k \le 568$

Verifies 5-dimensional inhomogeneous LLL certificates for $539 \le k \le 568$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_539_568 : List FiveDCert := [
  { k := 539, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x12c8ffbbe93d0590ed * radix256 +
            0x24790f5234edad7913b39d394acd7e842bab7e219bdcbcc81226159c7481bbc9) * radix256 +
          0x36778bfe03d5c3bb1c623dda511ffdae35cf0ed8d2be0c98740e6416b2649e75) : ℤ),
    w1 :=
      -(((0x1dc61540c0214ed04f * radix256 +
            0x38af32a19e1a72c6d1cb8995bed32828a8ce997cc70e9aa31382026b4f9fdae5) * radix256 +
          0x520827ee2edaddf5218288593ce0a716c1a702b4a463936a1079f54b1471f5b2) : ℤ),
    w2 :=
      -(((0x2b9e265906c645fa1c * radix256 +
            0xd61b2828b3cf93511c0a867adcee3db0ec29b41df8a946cee9a7b6750903c95) * radix256 +
          0x21f0b165ecafcaa9535fe21782b216ddf581e9aa412cad78d5f0a8794b74feb0) : ℤ),
    w3 :=
      -(((0x34bc912095d2ae2010 * radix256 +
            0x28e2ba4a9f9b1006ad099c66d986d42234c577a737a563b81fbdfc84a31d4781) * radix256 +
          0x2f0d9236508613db17a82a23bd84d47ebefab447504ef48f0adfd11e54a2a632) : ℤ),
    w4 :=
      -(((0x12c8ffbbe93d0590ed * radix256 +
            0x24790f5234edad7913b39d394acd7e842bab7e219bdcbcc81226159c7481bbc9) * radix256 +
          0x36778bfe03d5c3bb1c623dda511ffdae35cf0ed8d2be0c98740e626513b096ab) : ℤ),
    q :=
      (((0xafd1584d6e4493f62 * radix256 +
           0x1436234f692cc54dbe17ec5c7405a9a47d231b5b2b31dddb015beccedb1e1f1c) * radix256 +
         0x1b909bf02b051a3a05204a7eebc0a9688bd7f3dbd1a586d19c6f1e39bf75ab5e) : ℤ),
    nUb := (0x20a1be59b5e20de829e837400807ef58a925 : ℤ) },
  { k := 540, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x56b037c98dc2d6a0e4 * radix256 +
           0x6b4a5e39293f5d663a631cbfb423425a31540ff5637e3fc3f71a5f2ad0fcdc2) * radix256 +
         0x325141fcc0f8456d7323d1b33cde0f0ceffb26fc743c8e37b87d1e01e36724c2) : ℤ),
    w1 :=
      (((0x8965d54d3c9ddfe217 * radix256 +
           0x221d997dd4a02a356954b634947ba101f0dbb4cb2ff2dd7b91f4d3052f4c8278) * radix256 +
         0x396406bd6944c1c2c1ddc021034275a3a7c37bb8277992753bd05ea441fc30e7) : ℤ),
    w2 :=
      (((0xc948bbf969bcb8757f * radix256 +
           0x15d5d5413a6554a565758691012d0bb6be47fda07dec45c340a4229bdbacb440) * radix256 +
         0xbc35c532e23419267df9fb8817d2e61adf844580398e4d3e13e1a5eee87e5d12) : ℤ),
    w3 :=
      (((0xf35d6ea51c4b224108 * radix256 +
           0x8144ee8f6140e8854986258fc1fd625422dd62746a05ad2ed4ea3e6713995d3e) * radix256 +
         0xe72eb20bd38589ecf79d87bb14d996ab7afea399a3da1fadfd2fcb7c4f272998) : ℤ),
    w4 :=
      (((0x56b037c98dc2d6a0e4 * radix256 +
           0x6b4a5e39293f5d663a631cbfb423425a31540ff5637e3fc3f71a5f2ad0fcdc2) * radix256 +
         0x325141fcc0f8456d7323d1b33cde0f0ceffb26fc743c8e37b87d1a195e94bc42) : ℤ),
    q :=
      -(((0x32b59d83aedb094133 * radix256 +
            0x1b68f39a420c345f05ae846899396cdc4dc673cbd9baf97f52832d12823cb4b6) * radix256 +
          0x712c4c0a84c7c554eb9ee6dc6646696b7c854bbb33d043d835b75fbff2930fa) : ℤ),
    nUb := (0x210ed6e5d58365635a73196a816087053200 : ℤ) },
  { k := 541, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x64fd782182f8639a9 * radix256 +
            0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
          0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064e882b25352) : ℤ),
    w1 :=
      -(((0xa010c77fbb517ccd9 * radix256 +
            0x86124f7ae7cc58950863c13b2a60ddf1853676c01bbbd1b057e152883f97f49) * radix256 +
          0xc2ad8b05da16b873e703eea803dc4057bf268ea6cbeef585cee282299cc802af) : ℤ),
    w2 :=
      -(((0xea7de5896d7083ea2 * radix256 +
            0xe1520c77fc3824a2fa94f9524cc7b28a60f3c1f3912815f881c6008eb97ebba2) * radix256 +
          0x911fe52fd70d52852d674b3f1e36f3c8b5627f424df5db090079a03021a4d044) : ℤ),
    w3 :=
      -(((0x11b83dd3b1aa204b1a * radix256 +
            0x481c5ac4ac1ea1a79fbccd7f37071bdb1b7874e776a71f65424f7838366cb145) * radix256 +
          0xa574aefa37ad0bd0b1b02ebc4381dde2f3483faa608ee2f0480ae7dcfcc5ca79) : ℤ),
    w4 :=
      -(((0x64fd782182f8639a9 * radix256 +
            0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
          0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064c416075306) : ℤ),
    q :=
      (((0x3b134f5e38591932f * radix256 +
           0xad3ed22848fe7c408f52d0035477f22a356111c11a862a091f4b03a00015991d) * radix256 +
         0x67710f70d18ae53f0b7f96008caee7c0a41d4e22d0cc98a2116269e5c1e64f48) : ℤ),
    nUb := (0x217d277e0bd9b034e518f66a728ef86e5af7 : ℤ) },
  { k := 542, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x64fd782182f8639a9 * radix256 +
           0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
         0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064e882b25352) : ℤ),
    w1 :=
      (((0xa010c77fbb517ccd9 * radix256 +
           0x86124f7ae7cc58950863c13b2a60ddf1853676c01bbbd1b057e152883f97f49) * radix256 +
         0xc2ad8b05da16b873e703eea803dc4057bf268ea6cbeef585cee282299cc802af) : ℤ),
    w2 :=
      (((0xea7de5896d7083ea2 * radix256 +
           0xe1520c77fc3824a2fa94f9524cc7b28a60f3c1f3912815f881c6008eb97ebba2) * radix256 +
         0x911fe52fd70d52852d674b3f1e36f3c8b5627f424df5db090079a03021a4d044) : ℤ),
    w3 :=
      (((0x11b83dd3b1aa204b1a * radix256 +
           0x481c5ac4ac1ea1a79fbccd7f37071bdb1b7874e776a71f65424f7838366cb145) * radix256 +
         0xa574aefa37ad0bd0b1b02ebc4381dde2f3483faa608ee2f0480ae7dcfcc5ca79) : ℤ),
    w4 :=
      (((0x64fd782182f8639a9 * radix256 +
           0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
         0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064d64c5cd32c) : ℤ),
    q :=
      -(((0x3b134f5e38591932f * radix256 +
            0xad3ed22848fe7c408f52d0035477f22a356111c11a862a091f4b03a00015991d) * radix256 +
          0x67710f70d18ae53f0b7f96008caee7c0a41d4e22d0cc98a2116243a5a4537f78) : ℤ),
    nUb := (0x21ecb308c1f322bb478759fb6e37dd720484 : ℤ) },
  { k := 543, b := 730, Q := 748, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x64fd782182f8639a9 * radix256 +
           0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
         0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064e882b25352) : ℤ),
    w1 :=
      (((0xa010c77fbb517ccd9 * radix256 +
           0x86124f7ae7cc58950863c13b2a60ddf1853676c01bbbd1b057e152883f97f49) * radix256 +
         0xc2ad8b05da16b873e703eea803dc4057bf268ea6cbeef585cee282299cc802af) : ℤ),
    w2 :=
      (((0xea7de5896d7083ea2 * radix256 +
           0xe1520c77fc3824a2fa94f9524cc7b28a60f3c1f3912815f881c6008eb97ebba2) * radix256 +
         0x911fe52fd70d52852d674b3f1e36f3c8b5627f424df5db090079a03021a4d044) : ℤ),
    w3 :=
      (((0x11b83dd3b1aa204b1a * radix256 +
           0x481c5ac4ac1ea1a79fbccd7f37071bdb1b7874e776a71f65424f7838366cb145) * radix256 +
         0xa574aefa37ad0bd0b1b02ebc4381dde2f3483faa608ee2f0480ae7dcfcc5ca79) : ℤ),
    w4 :=
      (((0x64fd782182f8639a9 * radix256 +
           0x5b2252cf657e4948c1336c105e2e1bb4e2f255aae7359311e633118883e3e62c) * radix256 +
         0x5b3c7b95088bd334db8458a7772d58971b094083fb225ce3bd8064df6787933f) : ℤ),
    q :=
      -(((0x3b134f5e38591932f * radix256 +
            0xad3ed22848fe7c408f52d0035477f22a356111c11a862a091f4b03a00015991d) * radix256 +
          0x67710f70d18ae53f0b7f96008caee7c0a41d4e22d0cc98a21162307c7a5f577e) : ℤ),
    nUb := (0x225d7c71e34c9c5010c6a8ef633c72f02d4e : ℤ) },
  { k := 544, b := 730, Q := 748, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5cdfcf2a63f70748f * radix256 +
           0x5e8f7f40a06f5f9950802e84a61e35d2388212596fd5d7c431f66e48d668b968) * radix256 +
         0x868e7c2e804cb14f2721c82b759dc7e68fd4d7cf24cac1f868c7aa7aeae4a623) : ℤ),
    w1 :=
      (((0x9333c41d342d7acce * radix256 +
           0x943b78b354c30db303fdaff52da5c0635804661e8851db2572f9dde37153f665) * radix256 +
         0x288fa8b9e7c5ef56a54dbe2995ed3c06ca3ed57b8c09aec9099ab79c5aa2e490) : ℤ),
    w2 :=
      (((0xd7a5b82e2986e8115 * radix256 +
           0xa95e8fe6e2a558d31003faf4380b33804a27c193a1bb4045a1d9aaf3ab8b5465) * radix256 +
         0x1f1a260159e9e24cb1d5b651e89cf8469516bdfaa516f2152682f4eee415b363) : ℤ),
    w3 :=
      (((0x104bb2295bee5cc139 * radix256 +
           0x9873b4ba5a05655aa2622019b89fb36d13c27c881d66e1c2eb9c65a6ae105867) * radix256 +
         0xc13675245ab0b53dfc8b726461a5ac14690131fbfb86b2f0907650489d2cf6bf) : ℤ),
    w4 :=
      (((0x5cdfcf2a63f70748f * radix256 +
           0x5e8f7f40a06f5f9950802e84a61e35d2388212596fd5d7c431f66e48d668b968) * radix256 +
         0x868e7c2e804cb14f2721c82b759dc7e68fd4d7cf24cac1f868c7aa76bafab659) : ℤ),
    q :=
      -(((0x3653f4f2d0367383f * radix256 +
            0x35abf972b453ae19b37d817087878a911f8253c5187c036141036f9a9aeb3cfc) * radix256 +
          0xa2012c8b67793e077e2bf5fe204f74203a69fdac673eecd0a0d315fd7bb9f180) : ℤ),
    nUb := (0x22cf86aae5a797aab9fb777d623fc0000000 : ℤ) },
  { k := 545, b := 730, Q := 748, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x5cdfcf2a63f70748f * radix256 +
            0x5e8f7f40a06f5f9950802e84a61e35d2388212596fd5d7c431f66e48d668b968) * radix256 +
          0x868e7c2e804cb14f2721c82b759dc7e68fd4d7cf24cac1f868c7aa7aeae4a623) : ℤ),
    w1 :=
      -(((0x9333c41d342d7acce * radix256 +
            0x943b78b354c30db303fdaff52da5c0635804661e8851db2572f9dde37153f665) * radix256 +
          0x288fa8b9e7c5ef56a54dbe2995ed3c06ca3ed57b8c09aec9099ab79c5aa2e490) : ℤ),
    w2 :=
      -(((0xd7a5b82e2986e8115 * radix256 +
            0xa95e8fe6e2a558d31003faf4380b33804a27c193a1bb4045a1d9aaf3ab8b5465) * radix256 +
          0x1f1a260159e9e24cb1d5b651e89cf8469516bdfaa516f2152682f4eee415b363) : ℤ),
    w3 :=
      -(((0x104bb2295bee5cc139 * radix256 +
            0x9873b4ba5a05655aa2622019b89fb36d13c27c881d66e1c2eb9c65a6ae105867) * radix256 +
          0xc13675245ab0b53dfc8b726461a5ac14690131fbfb86b2f0907650489d2cf6bf) : ℤ),
    w4 :=
      -(((0x5cdfcf2a63f70748f * radix256 +
            0x5e8f7f40a06f5f9950802e84a61e35d2388212596fd5d7c431f66e48d668b968) * radix256 +
          0x868e7c2e804cb14f2721c82b759dc7e68fd4d7cf24cac1f868c7aa78d2efae3e) : ℤ),
    q :=
      (((0x3653f4f2d0367383f * radix256 +
           0x35abf972b453ae19b37d817087878a911f8253c5187c036141036f9a9aeb3cfc) * radix256 +
         0xa2012c8b67793e077e2bf5fe204f74203a69fdac673eecd0a0d311918db10fdc) : ℤ),
    nUb := (0x2342d4aad0e785abce9d1833784b641cd7e5 : ℤ) },
  { k := 546, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x4b143de44143f5b7c5 * radix256 +
            0x4995a76251b536a3c2a5d4c2af05c88132111c4c768c3473db84c961003e5af1) * radix256 +
          0x2534499fc05ee2cf24e0415c51a27f3fd051775e2aa70a46e6edc90c0d9dd87c) : ℤ),
    w1 :=
      -(((0x76ff5cc99618308879 * radix256 +
            0xf9a6a8172b1a0ecf6159564a3930203b40d2e88e1f4f2730ac01173e4ca495ad) * radix256 +
          0xe844b54999b8e315774243cdd767fd961345d0c10f6634e3289aef6b8cb667c7) : ℤ),
    w2 :=
      -(((0xae5404f3a48bdb7353 * radix256 +
            0xc318b573751aa2ff456d90a89116a4b629f87a793a75c537fcf0ccb484960b76) * radix256 +
          0x7e0179302e60548d1a4e8ee44698f58db556c98aef606913c6dbbc112052f64c) : ℤ),
    w3 :=
      -(((0xd2c60a52646e68be95 * radix256 +
            0x505d851aad361dd004c1e55c50bdfb79fb5869642f37e9a8fdb17319b778ac6f) * radix256 +
          0x64c1c7c31e241f70fe86a2f2518e3e82a8fc3fa1acccb9ccdc432aeb14cd3c1a) : ℤ),
    w4 :=
      -(((0x4b143de44143f5b7c5 * radix256 +
            0x4995a76251b536a3c2a5d4c2af05c88132111c4c768c3473db84c961003e5af1) * radix256 +
          0x2534499fc05ee2cf24e0415c51a27f3fd051775e2aa70a46e6edc8fe837f86bf) : ℤ),
    q :=
      (((0x2beb1ee554d43ad0b4 * radix256 +
           0xb01100b4d964d82b9eb381878a2a57ba0ec1cc41a8c2f2bcd07c4ddd4c663abc) * radix256 +
         0xc3106ba9d95a00465262027185c57e5642f45962e4bf2a9c41ad43207c26d057) : ℤ),
    nUb := (0x23b7696e46f696110e505d82794dbae3c7fc : ℤ) },
  { k := 547, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x8a3c35e7a4b389a99 * radix256 +
            0xde2d3d25c67f9907595e9474baa8a4710f2f5dffcc7955a54fc225d6125c77b2) * radix256 +
          0xcc2c36c67e668cd067f2ff4f6e70a2563c40aeff8254f363c5fa1e76cf3209db) : ℤ),
    w1 :=
      -(((0xdb18fc995229f7299 * radix256 +
            0xe5118d4f33e2b2026bb7bd90ae7d2e99909b1028945dcc2d92cc59ddbaf3f84e) * radix256 +
          0xf41339e710fc75d4d0ba8dcfabde9f4550158efdf50bcce48e88c3607c585070) : ℤ),
    w2 :=
      -(((0x140f8e15e00e958e8e * radix256 +
            0xc496d0bf3e793b71aa9a95716e11260413153ec6d65eb65e360c21d9d70988f5) * radix256 +
          0xb57faec12c9a1d8e55aba289de85d913cb34591ed1d1486f58cf2211a8d112bc) : ℤ),
    w3 :=
      -(((0x184134461a3675214e * radix256 +
            0xbf63a082cca335e429f47106157c768372e37f00645f521583249738ffcedf6c) * radix256 +
          0xa10cb0fd55b1705b7a2e439b014740afb58e7b1fabb7cb51659486239c4c781c) : ℤ),
    w4 :=
      -(((0x8a3c35e7a4b389a99 * radix256 +
            0xde2d3d25c67f9907595e9474baa8a4710f2f5dffcc7955a54fc225d6125c77b2) * radix256 +
          0xcc2c36c67e668cd067f2ff4f6e70a2563c40aeff8254f363c5fa1e7607c3a482) : ℤ),
    q :=
      (((0x50dcc6b1ad766d800 * radix256 +
           0x6e450296d6318fb1259291bf3d48a28816bb228c7e47688430a3407a897809c) * radix256 +
         0x27e703209295e90468c78e803d6dfcef13d4dffe72b6d980c88ea691fcb1e746) : ℤ),
    nUb := (0x242d47f78bb1f193329587da952b03fa306c : ℤ) },
  { k := 548, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x74d3c9f53cbce3edbc * radix256 +
           0x837986842fcabda7edd311c3751ec4ea73946b4987751833cf4b0aac3e3607c7) * radix256 +
         0xa49441d634ac27f944bc20398cefc23c10ae7c1ad7890d6604841ee8b4f00393) : ℤ),
    w1 :=
      (((0xb92ab950699ccffa90 * radix256 +
           0x606e38a8aa668f48355c8d4b403264d961c0771c455dd51c899801094b78f2ed) * radix256 +
         0xef5f0277268c67a720edeac3b0fc40274c27893e9e69a2f626adfaaf8ae1c323) : ℤ),
    w2 :=
      (((0x10f43bc3c8bd41cd724 * radix256 +
           0x4d4f0070887bed5f6735a1516293c83bd981b91bf98a4178c55e307c06c447d5) * radix256 +
         0x98c56980423a97469b00fb377b4a214bd1c23f210f5d31a5de45f90ce9533b9e) : ℤ),
    w3 :=
      (((0x147f9c7435993d3c413 * radix256 +
           0xaa5c069a738462f98baa6db066c3c4e006dffdb4236ccb7df77fda085b729e2) * radix256 +
         0x22b9a7f249c1c297b031c1a20da820bfdb5e6cbb7027c6f9c043f076ade03ab3) : ℤ),
    w4 :=
      (((0x74d3c9f53cbce3edbc * radix256 +
           0x837986842fcabda7edd311c3751ec4ea73946b4987751833cf4b0aac3e3607c7) * radix256 +
         0xa49441d634ac27f944bc20398cefc23c10ae7c1ad7890d6604841ee3709176d2) : ℤ),
    q :=
      -(((0x4456ef5b2cdfec0cd3 * radix256 +
            0xdcf4b2247a9bd1a047897b87cb139feeee2c0bd2bde8bce8ba4cf65d0d42eb26) * radix256 +
          0x4acac0a0f1e03faddc31ca8a240c7deb3b790d23c6e095902229e700e625199c) : ℤ),
    nUb := (0x24a4734e8cdd68ee02785a4f921b3db5ee00 : ℤ) },
  { k := 549, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5cb20d5b4bbba60d22 * radix256 +
           0xbae79fa414db8257e0b158e237abd9c09dbfe328ecaec94ecc8801d78fc10a11) * radix256 +
         0x91ce67304b14725e49a2348b4372b8df614981d96564f2b4ea337c6e538566d) : ℤ),
    w1 :=
      (((0x92eb3e2a87792a7f9c * radix256 +
           0x9810e8741e6a99b6ab5704493d142f43b9419d24aa4090962c6184fa211b9642) * radix256 +
         0xcfd58677f49b7f0aa969a3f661a2dd2a00b730c0296d7372a5fbf8069b78d3d3) : ℤ),
    w2 :=
      (((0xd73b798ee59537b8d1 * radix256 +
           0xb0a72a3d7877376e2e8df00378a3b915fe25a4e707dfa3f019bfe55ef22846e6) * radix256 +
         0x9552bb07847a5fd2893e3e50dad4b3f9050485d373e1ef7fe63502bfef28582b) : ℤ),
    w3 :=
      (((0x1043aadc4048c345494 * radix256 +
           0x79529f8d7a9a22763d1151a8d3a025ba0d505afbacc905dd46b9dfb7b7d07768) * radix256 +
         0x261983a1bd641c9b34c04a21032d6e261973d47d09863d190dce49207a1502f) : ℤ),
    w4 :=
      (((0x5cb20d5b4bbba60d22 * radix256 +
           0xbae79fa414db8257e0b158e237abd9c09dbfe328ecaec94ecc8801d78fc10a11) * radix256 +
         0x91ce67304b14725e49a2348b4372b8df614981d96564f2b4ea337c4ce4b6c59) : ℤ),
    q :=
      -(((0x363930cf3bbd847279 * radix256 +
            0xdd2948d0098f175ecaa5ab67056855831b81b9fbbd91c7475fd98322915a8c31) * radix256 +
          0xc6b8a004efea37e4c4cf80adad6bb19c0aa298a2931724475758c4b60029ad71) : ℤ),
    nUb := (0x251cee80ea1e9c535e714fbb870e611faf9e : ℤ) },
  { k := 550, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x48fc2d69a53266db51 * radix256 +
            0x8ee8c63559481c787c55e61e5be10f12b26dfa1623b270a13a3ac37d3e5a3837) * radix256 +
          0x2879164aa93af91e1a7036b667fc35ba84e105de06d3f47e6fe7613c0d76c391) : ℤ),
    w1 :=
      -(((0x73adb8745623e3d20c * radix256 +
            0xaba0a0980f963fad9cda668f0fdded59cad48f2edf9ee1b671df22814b1c6db3) * radix256 +
          0x53628fcc1fc3d9fb62c397a90663097f3c15ee6fc5e2488a2e6bb9c35e5cbba9) : ℤ),
    w2 :=
      -(((0xa9775100dacc870a10 * radix256 +
            0x2b6d37ab23fb6f3d8c062d3150ba5a3100e8388fe0b8d46109aa5c6e928cb84e) * radix256 +
          0x1c0322a67e20216fd44a2c5e00a0d9bc5c0091b2a1c5c53286884cd3e6647bc) : ℤ),
    w3 :=
      -(((0xcce51e0beeffc1d979 * radix256 +
            0x7853947a0a4ff10e04787c87f941794e010fb2db33f9a1eb68ce9395d5b0f923) * radix256 +
          0xd0a60e604e4c69574dca80656fa9dbc60d5e419ddc41be7db6bcfb7e3f9027c1) : ℤ),
    w4 :=
      -(((0x48fc2d69a53266db51 * radix256 +
            0x8ee8c63559481c787c55e61e5be10f12b26dfa1623b270a13a3ac37d3e5a3837) * radix256 +
          0x2879164aa93af91e1a7036b667fc35ba84e105de06d3f47e6fe7613b3adf9fb1) : ℤ),
    q :=
      (((0x2ab18b0ab0f17cf6bb * radix256 +
           0x1cb7da62b64e233520848070b3fcde4718669518bbec711537a45f040cc2357c) * radix256 +
         0x2ae979817688e0dd485360f29e66d3c4b734e891bf0e540bbe845a49d63c624d) : ℤ),
    nUb := (0x2596bca1fcff9ec9eea6ea56f0d0ade7fd54 : ℤ) },
  { k := 551, b := 730, Q := 748, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x40c46983c1fd9817ae * radix256 +
           0x8c6c45bc2752a53eaae79bf96ea35939c2820865a4569032f4e9825b2d21e5f9) * radix256 +
         0xf443ac36fb3fadffddfddcf1aa6448cc2a146bde0be201c3ee2ebf2b8faa84c1) : ℤ),
    w1 :=
      (((0x66a754df32e169cdd5 * radix256 +
           0x47b6cd75873802681d13a2d67c5165422565c0d47d1363c8861863c12f1e3fda) * radix256 +
         0xeb65cd67e5e07aece2c89693adf5da4f9fbaae50bb35e53f3faf3e2e2bb9ad2a) : ℤ),
    w2 :=
      (((0x9662865b9138ed8ef5 * radix256 +
           0x4e4f0de8825159477ddcc80f84054b151fb3d5a71838f3762ca38952190ec7c) * radix256 +
         0xf0b32987f507ce8eaf1bcf4f4a32dc42d9832a7d46ede294b8f2ebcf1307e321) : ℤ),
    w3 :=
      (((0xb5d31a096701194bbb * radix256 +
           0xb81bd89792ccbdf47f6510663b6800d4232e3bf462e717c899958961bb9644df) * radix256 +
         0xbe24e542d5cadd4cc669e71cc5da742e93fe8e0ad9e71b6ff86c510017ff201f) : ℤ),
    w4 :=
      (((0x40c46983c1fd9817ae * radix256 +
           0x8c6c45bc2752a53eaae79bf96ea35939c2820865a4569032f4e9825b2d21e5f9) * radix256 +
         0xf443ac36fb3fadffddfddcf1aa6448cc2a146bde0be201c3ee2ebf2b323a0a48) : ℤ),
    q :=
      -(((0x25e2eb5b70e3d1b626 * radix256 +
            0xbb4a87b95fe55d29722c06dd0dae0c0862e3b86ed8bcd395912ee16601fc59e0) * radix256 +
          0xf7222130eaa0cced04cab9a20391918375a64272af53e37b51807fcadf204fbe) : ℤ),
    nUb := (0x2611e0cae0f918f81dbe17bcfca8b4e77cfa : ℤ) },
  { k := 552, b := 730, Q := 748, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x4526a368ea94342a2b * radix256 +
            0xfef0497e6f6ec9c489debd3869c073999b6a0d355b0a2ca69d56adfc0deed226) * radix256 +
          0x720f5b0a0c0b11518c3b976ec7c51684902cc7f9b2f829bd4720613b69ebb7f1) : ℤ),
    w1 :=
      -(((0x6d9a04952006450415 * radix256 +
            0xa193c4ff258f796cf652778f892e44314079ae0e104ec621b082e602449abd60) * radix256 +
          0xd95b6bb2f4baf2f696bbc54b5961db71714cfb96615519cf7907548c63bcf3d2) : ℤ),
    w2 :=
      -(((0xa09040d62c34e9eee3 * radix256 +
            0x1ba00f2df3f0f322d16bf27f722cba44d586d9c8e4a49a14f47c1f3afe267c24) * radix256 +
          0xe5fc8eec00d24e9adb6eeb077e0146875dfc0816449ca6b6eaf5d220300a45b8) : ℤ),
    w3 :=
      -(((0xc22196bce965b7518f * radix256 +
            0xb26578becf198a05eadb220547ce90472050497b3ae36495294d286b0c424651) * radix256 +
          0xde87afe302dc1dd92142ab128c07de2064a045254e75e11ef5f7940f8d7233b6) : ℤ),
    w4 :=
      -(((0x4526a368ea94342a2b * radix256 +
            0xfef0497e6f6ec9c489debd3869c073999b6a0d355b0a2ca69d56adfc0deed226) * radix256 +
          0x720f5b0a0c0b11518c3b976ec7c51684902cc7f9b2f829bd4720613b3809f6da) : ℤ),
    q :=
      (((0x2873612c357210d9e9 * radix256 +
           0xa2a37b80b620afa86c73ba571f6dd097a50fa0d8b544997b132c380636abeb3a) * radix256 +
         0x674c10a8e8afe1a50a802ddc919cc4ece120339cae5cf01231e6f3bc14357d99) : ℤ),
    nUb := (0x268e5e1a7b83eedc0a68a352e328cfc30000 : ℤ) },
  { k := 553, b := 730, Q := 748, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1fc1ba07e8ef74bf53 * radix256 +
           0x1664004688bcf9760f2c57956943d4f2caeb6a47f22942c6ac7f330102a6a993) * radix256 +
         0x19ed05703ceab5616da04c8c7a6a399299828228a7e1f99984c3793e059a8038) : ℤ),
    w1 :=
      (((0x32554fdae7b64edfa7 * radix256 +
           0x63d4412502b134d776a21551ec910fb3f4c0f9315dc9111c793a1015b87582cf) * radix256 +
         0x35ce6074632c7cd89d95e1ba4b06bda5cebad1b5dfd5804a1b9cb5a68cfbeabd) : ℤ),
    w2 :=
      (((0x49bca40ac74d46c507 * radix256 +
           0xc6aeacd2efe21c28eb21bfcea52f0dcb2b4e357c0f8f9af4434148e8858c806f) * radix256 +
         0x67227ad86c0f007911a8001c8b2652ea718b9027a701c2c30300144730301074) : ℤ),
    w3 :=
      (((0x592707395d21ccb0be * radix256 +
           0x7801397bdada3b64b93cef8ee156851f5de6fe8331f59cba62608fe154b22b2f) * radix256 +
         0xac4ae630a06fa363442a8ee33a87e1c7da8190da18e5ef97c5c95db5e384030d) : ℤ),
    w4 :=
      (((0x1fc1ba07e8ef74bf53 * radix256 +
           0x1664004688bcf9760f2c57956943d4f2caeb6a47f22942c6ac7f330102a6a993) * radix256 +
         0x19ed05703ceab5616da04c8c7a6a399299828228a7e1f99984c3793dfa26525f) : ℤ),
    q :=
      -(((0x129395d2fec6da2054 * radix256 +
            0x4d7040de79f43b616775bdbc834d3ac129d58ee96b9fce55ccbadd14b5ced93c) * radix256 +
          0x1be15b042641c7772ff5952dd09c841335384f8d37f386b096d93c812a9eb3f6) : ℤ),
    nUb := (0x270c37b584326bf119e0b1092dedb44be65d : ℤ) },
  { k := 554, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1e893fb3a9cd26d82c * radix256 +
           0x3445064b0a1c90b607394771e675b551f1b2797048360bf5c5955bd5f12839ad) * radix256 +
         0xa3ad77b7323bc92c672eb37e21e3c28b2d5fd7d7981f3a2193f83e6b3f7f4135) : ℤ),
    w1 :=
      (((0x30660bd7dd727eee97 * radix256 +
           0x48f298d1801f8a510ef1193c9b97f8a49afa36f6a16fd194113fbff697a64a99) * radix256 +
         0x43818658aaff0ae12e03ba5d011786169a424bcb03abc726f9b5b99502a5b6e2) : ℤ),
    w2 :=
      (((0x46e716f6431f48a8a4 * radix256 +
           0x4c96789d408216207caf0de0056df2d648c97cce0d471a43e8d22dd4329ff68e) * radix256 +
         0x8d260937a5c40d83790b4c74a7ecec919461a4ab3a5032e839ce56589d0510af) : ℤ),
    w3 :=
      (((0x55b9cac025a5dc93ec * radix256 +
           0x18b4b63718be068b0bd11319f65058cd48181a352b3c167aaa32777378506d56) * radix256 +
         0xc9edf0b0eed7cdc6ff4f82706326b548df9f603b81d8eed9388399717e0c154f) : ℤ),
    w4 :=
      (((0x1e893fb3a9cd26d82c * radix256 +
           0x3445064b0a1c90b607394771e675b551f1b2797048360bf5c5955bd5f12839ad) * radix256 +
         0xa3ad77b7323bc92c672eb37e21e3c28b2d5fd7d7981f3a2193f83e6b39fd8436) : ℤ),
    q :=
      -(((0x11dccc2433a558166b * radix256 +
            0x14ad92867602f99b07b7d1cab5224352a947bd865939c59e4baa6420a67e10eb) * radix256 +
          0x9fd40ea178c341b4c6d506dedf33c38b6ce273f36b8c8d0565bd7b35a11011db) : ℤ),
    nUb := (0x278b70c68cd0f943d5803a6dc303d235624c : ℤ) },
  { k := 555, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x85b63ca2f6fb70d72 * radix256 +
            0x6e92c40a08b5461b277065f53da662bc27d2c90c3419ac2178768bf3f6d245af) * radix256 +
          0x3db6688bb4631743bb068316f732486e802c1bb5732a2ffae4415fbc10ab4819) : ℤ),
    w1 :=
      -(((0xd3eda44e163ace187 * radix256 +
            0xb82512e8eb6c15c0271d425ad51abd4740585c93f7a7d8e2498a176b22ae3382) * radix256 +
          0x7da125c6d509e0e8c541b19959a78f1afbee1c3dbb5b3b1457dd15c806d496f0) : ℤ),
    w2 :=
      -(((0x13678260ed30da589b * radix256 +
            0xca9d6fa5c4bfec705042eaa149a3366719e6163e145424c62ae884204911089a) * radix256 +
          0x566994c8306a337cb2f954cefd86f54da340fe7bf660b29667920c8d60bca4dc) : ℤ),
    w3 :=
      -(((0x177606c871e352f1c3 * radix256 +
            0xff736b745168e94336eddc72208512472ba2d8bcbdb9dca5c989dae41893fce3) * radix256 +
          0xda5683b9cbd695c9ec1d8c5f8de45ba04d5de277b9f142aef7b0f3cfbdc8062c) : ℤ),
    w4 :=
      -(((0x85b63ca2f6fb70d72 * radix256 +
            0x6e92c40a08b5461b277065f53da662bc27d2c90c3419ac2178768bf3f6d245af) * radix256 +
          0x3db6688bb4631743bb068316f732486e802c1bb5732a2ffae4415fbc0fea604e) : ℤ),
    q :=
      (((0x4e3767ab1f3f5d415 * radix256 +
           0x49924edee2b6cfa4ffacdc6597745a8b18859387c38e2cc0d1138b772bdbedd3) * radix256 +
         0x3feabd3b20a6c9a50a3b2e82627546ac7bc2008848310b19739bb60d969db716) : ℤ),
    nUb := (0x280c0c7e098e60f4bda3880590ad29b728b6 : ℤ) },
  { k := 556, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1534d887cc4781a4ac * radix256 +
            0xf6d41a2ad03fd5cdd82e07795cb385f838f0b505e90069f1e022775008c2b2f7) * radix256 +
          0xd0bc30248d4f0661e9320028d118f0b4a47f30cf32a3d69e537a043f4c02589d) : ℤ),
    w1 :=
      -(((0x219c845d67a4ec6cbe * radix256 +
            0x4db8f53238b111a500f03a2120c40291cfb65f5d87d369ca56f20b2611e3b4f9) * radix256 +
          0xe85c3f834a18a51abbef9cd78fae90e31bc79d3201c2c23ce26ebaa46476040b) : ℤ),
    w2 :=
      -(((0x313d63bf430babf2c3 * radix256 +
            0x99eae39094c98e1b52fffbb9932e6d8be99046f70fa8d2062c6a3e5839aecdf6) * radix256 +
          0x33e053f30d7bc952a2d2e8ff3a0cbc558da59dcd86b7c77f8da20622d33ae3e3) : ℤ),
    w3 :=
      -(((0x3b88b27133469e1827 * radix256 +
            0x180f0e6bf064059c4f6e8263ea8049e4a9d3edebb7a3a425173ac5016c1c8dc8) * radix256 +
          0xdfc2c5bb56551918e16aca34530592b0528e1b984ec9aecdc47f50c17c0dd2eb) : ℤ),
    w4 :=
      -(((0x1534d887cc4781a4ac * radix256 +
            0xf6d41a2ad03fd5cdd82e07795cb385f838f0b505e90069f1e022775008c2b2f7) * radix256 +
          0xd0bc30248d4f0661e9320028d118f0b4a47f30cf32a3d69e537a043f4b0d9743) : ℤ),
    q :=
      (((0xc67abd59b5d6ac811 * radix256 +
           0x56e4db0768713bd728c232a7c4107c9996c5aa579ed2ffd876cf93d609210202) * radix256 +
         0x17a00f5ebcc99eb8d2bd9caebe95a02e77486c62cf1eeb9e8ef4b66729cc8269) : ℤ),
    nUb := (0x288e0e12592ba2aabc05a0e4b44149b61a00 : ℤ) },
  { k := 557, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1534d887cc4781a4ac * radix256 +
           0xf6d41a2ad03fd5cdd82e07795cb385f838f0b505e90069f1e022775008c2b2f7) * radix256 +
         0xd0bc30248d4f0661e9320028d118f0b4a47f30cf32a3d69e537a043f4c02589d) : ℤ),
    w1 :=
      (((0x219c845d67a4ec6cbe * radix256 +
           0x4db8f53238b111a500f03a2120c40291cfb65f5d87d369ca56f20b2611e3b4f9) * radix256 +
         0xe85c3f834a18a51abbef9cd78fae90e31bc79d3201c2c23ce26ebaa46476040b) : ℤ),
    w2 :=
      (((0x313d63bf430babf2c3 * radix256 +
           0x99eae39094c98e1b52fffbb9932e6d8be99046f70fa8d2062c6a3e5839aecdf6) * radix256 +
         0x33e053f30d7bc952a2d2e8ff3a0cbc558da59dcd86b7c77f8da20622d33ae3e3) : ℤ),
    w3 :=
      (((0x3b88b27133469e1827 * radix256 +
           0x180f0e6bf064059c4f6e8263ea8049e4a9d3edebb7a3a425173ac5016c1c8dc8) * radix256 +
         0xdfc2c5bb56551918e16aca34530592b0528e1b984ec9aecdc47f50c17c0dd2eb) : ℤ),
    w4 :=
      (((0x1534d887cc4781a4ac * radix256 +
           0xf6d41a2ad03fd5cdd82e07795cb385f838f0b505e90069f1e022775008c2b2f7) * radix256 +
         0xd0bc30248d4f0661e9320028d118f0b4a47f30cf32a3d69e537a043f4b87f7f0) : ℤ),
    q :=
      -(((0xc67abd59b5d6ac811 * radix256 +
            0x56e4db0768713bd728c232a7c4107c9996c5aa579ed2ffd876cf93d609210202) * radix256 +
          0x17a00f5ebcc99eb8d2bd9caebe95a02e77486c62cf1eeb9e8ef4b666219a7799) : ℤ),
    nUb := (0x291178bfcd335c75dfc5aa7bf6e1240b6f20 : ℤ) },
  { k := 558, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1f82431557e314fe39 * radix256 +
           0x3232e613b4405830ed42175329181ef82a174ce735201d83291b467e2bb7ab4) * radix256 +
         0x38e856be22c574b32a24e3bc7b7c4bf33614632a8a706da9f03518db2250e1b4) : ℤ),
    w1 :=
      (((0x31f0b90d71dc648ee8 * radix256 +
           0x8c072987dc21ed3cf5d4b5fd4151317025e5b1fbc364607b82035d5bfabaacb6) * radix256 +
         0x2105a76736db8fbedad6264918d8ec2f1ccede264a3990fcb91fa2bd9a00d2c9) : ℤ),
    w2 :=
      (((0x492947cc56020b05e9 * radix256 +
           0x34a49e04277ab1b5561b35652e0a41b98e1c9c66f6913dbb7a51992fe280168c) * radix256 +
         0x900229b40da21e379c4a5b1b1846277ff7dcad0cf787ebba7e689a010612989f) : ℤ),
    w3 :=
      (((0x5874dc46a621c81ded * radix256 +
           0x19e6f28defaf1e369145c75de19b556ebab96dc1e11aac2a73a04f016bf05000) * radix256 +
         0xd9c297ecbb83ecab3116ae4ce5637c411f52c266faf6ec35b4d6ee51c2425187) : ℤ),
    w4 :=
      (((0x1f82431557e314fe39 * radix256 +
           0x3232e613b4405830ed42175329181ef82a174ce735201d83291b467e2bb7ab4) * radix256 +
         0x38e856be22c574b32a24e3bc7b7c4bf33614632a8a706da9f03518db21f5f764) : ℤ),
    q :=
      -(((0x126e75f819f94f90af * radix256 +
            0x88e3fb26a0dde7b9e70094880ebfaf80a3443d2d50125ea34f71a8f417ff3201) * radix256 +
          0xe81d50a914161b0bb0b1428c9d5ca03be6ba7afbbfc92352c8ea89e33d0688ba) : ℤ),
    nUb := (0x29964fc8b238cba30d4432927ab86682f6a4 : ℤ) },
  { k := 559, b := 730, Q := 748, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1f82431557e314fe39 * radix256 +
           0x3232e613b4405830ed42175329181ef82a174ce735201d83291b467e2bb7ab4) * radix256 +
         0x38e856be22c574b32a24e3bc7b7c4bf33614632a8a706da9f03518db2250e1b4) : ℤ),
    w1 :=
      (((0x31f0b90d71dc648ee8 * radix256 +
           0x8c072987dc21ed3cf5d4b5fd4151317025e5b1fbc364607b82035d5bfabaacb6) * radix256 +
         0x2105a76736db8fbedad6264918d8ec2f1ccede264a3990fcb91fa2bd9a00d2c9) : ℤ),
    w2 :=
      (((0x492947cc56020b05e9 * radix256 +
           0x34a49e04277ab1b5561b35652e0a41b98e1c9c66f6913dbb7a51992fe280168c) * radix256 +
         0x900229b40da21e379c4a5b1b1846277ff7dcad0cf787ebba7e689a010612989f) : ℤ),
    w3 :=
      (((0x5874dc46a621c81ded * radix256 +
           0x19e6f28defaf1e369145c75de19b556ebab96dc1e11aac2a73a04f016bf05000) * radix256 +
         0xd9c297ecbb83ecab3116ae4ce5637c411f52c266faf6ec35b4d6ee51c2425187) : ℤ),
    w4 :=
      (((0x1f82431557e314fe39 * radix256 +
           0x3232e613b4405830ed42175329181ef82a174ce735201d83291b467e2bb7ab4) * radix256 +
         0x38e856be22c574b32a24e3bc7b7c4bf33614632a8a706da9f03518db22236c8c) : ℤ),
    q :=
      -(((0x126e75f819f94f90af * radix256 +
            0x88e3fb26a0dde7b9e70094880ebfaf80a3443d2d50125ea34f71a8f417ff3201) * radix256 +
          0xe81d50a914161b0bb0b1428c9d5ca03be6ba7afbbfc92352c8ea89e2da88b210) : ℤ),
    nUb := (0x2bddb8e8e8dbde7889593554cc2aa02506ca : ℤ) },
  { k := 560, b := 730, Q := 748, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000000003,
    w0 :=
      (((0x33497c4f9ef79cc44a * radix256 +
           0x16696f5e472cac4dc6d5c9431c0ea3294fc88bd781bdf66790740861dc944e4) * radix256 +
         0x6e2c37ccd99ae1e73ff88481719c9a15f13db314f6fb3f060abe15ad15eb3dd3) : ℤ),
    w1 :=
      (((0x5149be0846a5c0135e * radix256 +
           0x791037ac3dec44409f9773ec935b803b913bd2cbe4d3bb3b98482ca7329fa94) * radix256 +
         0xe3d87497e9b6de39c0a5dd8eec86c527a348027bec237320e1c819fbc7a2aec3) : ℤ),
    w2 :=
      (((0x7715b8b1c6c38a4768 * radix256 +
           0xad5bde6228489849795a8af3ea09189d368cecdfba365467e39346309964cba2) * radix256 +
         0x8a1a86fde2bba19abfb0db3d0179809df833e203733477db3991c2ceb9db9d4b) : ℤ),
    w3 :=
      (((0x8ffb204134680ab9be * radix256 +
           0x65efe77bd564a8366ff954f94d4129521fba5076f3e7b9c1650b87db07f39d90) * radix256 +
         0x35a82c2c870fe1d41fdd19153b259ffb613aa11bd9473f2d86575ac1344bab5a) : ℤ),
    w4 :=
      (((0x33497c4f9ef79cc44a * radix256 +
           0x16696f5e472cac4dc6d5c9431c0ea3294fc88bd781bdf66790740861dc944e4) * radix256 +
         0x6e2c37ccd99ae1e73ff88481719c9a15f13db314f6fb3f060abe15ad15c63ee7) : ℤ),
    q :=
      -(((0x1e0041b8a7ae234f14 * radix256 +
            0x62a6c84df6bf97f2d8c1aaa9774cdd12417346f46315c4d407d42445560b5b0) * radix256 +
          0x75ac3ccb101bfc5280ad590d7aea2b11b20a4f66f528341ad70a044f024ec25f) : ℤ),
    nUb := (0x2c6b1a14ef1ccb2fb255054e85ed64000000 : ℤ) },
  { k := 561, b := 730, Q := 748, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000000003,
    w0 :=
      (((0x33497c4f9ef79cc44a * radix256 +
           0x16696f5e472cac4dc6d5c9431c0ea3294fc88bd781bdf66790740861dc944e4) * radix256 +
         0x6e2c37ccd99ae1e73ff88481719c9a15f13db314f6fb3f060abe15ad15eb3dd3) : ℤ),
    w1 :=
      (((0x5149be0846a5c0135e * radix256 +
           0x791037ac3dec44409f9773ec935b803b913bd2cbe4d3bb3b98482ca7329fa94) * radix256 +
         0xe3d87497e9b6de39c0a5dd8eec86c527a348027bec237320e1c819fbc7a2aec3) : ℤ),
    w2 :=
      (((0x7715b8b1c6c38a4768 * radix256 +
           0xad5bde6228489849795a8af3ea09189d368cecdfba365467e39346309964cba2) * radix256 +
         0x8a1a86fde2bba19abfb0db3d0179809df833e203733477db3991c2ceb9db9d4b) : ℤ),
    w3 :=
      (((0x8ffb204134680ab9be * radix256 +
           0x65efe77bd564a8366ff954f94d4129521fba5076f3e7b9c1650b87db07f39d90) * radix256 +
         0x35a82c2c870fe1d41fdd19153b259ffb613aa11bd9473f2d86575ac1344bab5a) : ℤ),
    w4 :=
      (((0x33497c4f9ef79cc44a * radix256 +
           0x16696f5e472cac4dc6d5c9431c0ea3294fc88bd781bdf66790740861dc944e4) * radix256 +
         0x6e2c37ccd99ae1e73ff88481719c9a15f13db314f6fb3f060abe15ad15d8be5d) : ℤ),
    q :=
      -(((0x1e0041b8a7ae234f14 * radix256 +
            0x62a6c84df6bf97f2d8c1aaa9774cdd12417346f46315c4d407d42445560b5b0) * radix256 +
          0x75ac3ccb101bfc5280ad590d7aea2b11b20a4f66f528341ad70a044eda15991d) : ℤ),
    nUb := (0x2cfa011f4649183129e7c566c35ed0a0df6f : ℤ) },
  { k := 562, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x13c7393a471487c610 * radix256 +
            0xfe436894a92ec541cd993b1eff2f6843125b13ef04c9dd8e46758c1e3b0dca30) * radix256 +
          0x3543e10eb6d56d3415d3a0c4f6204e22bb294fea6c8ad15c1a88fcd1f39a5c1f) : ℤ),
    w1 :=
      -(((0x1f5904fad4c95b8475 * radix256 +
            0x7b89d9f2e7bcd7071424c14187e48693932e0b30fae8db383781256e786f4dde) * radix256 +
          0xc2d2cd30b2db4e7ae5cfb745d3add8f886792455a1e9e22428a8773e2da1dbfa) : ℤ),
    w2 :=
      -(((0x2dec70e570c17f417f * radix256 +
            0x78b7405e00cde694233f558ebbfed6e3a8705078c3a516ac6941ad00b6e4b515) * radix256 +
          0xfa185d49d519836323668021e933591e005734f67bac8c20bb2928cdb3c904ac) : ℤ),
    w3 :=
      -(((0x378643fa8e46429bd1 * radix256 +
            0x4c08f4ede5b589ffdeb38d9b6ba5d3e36500e2b512cd0d96f16b38d99c034d8f) * radix256 +
          0x5be5943fcb8bf528eec66ac855c223ba41e7deb4de5052f7d1806c6f720959d3) : ℤ),
    w4 :=
      -(((0x13c7393a471487c610 * radix256 +
            0xfe436894a92ec541cd993b1eff2f6843125b13ef04c9dd8e46758c1e3b0dca30) * radix256 +
          0x3543e10eb6d56d3415d3a0c4f6204e22bb294fea6c8ad15c1a88fcd1f396cb09) : ℤ),
    q :=
      (((0xb91cbc08db4d3be64 * radix256 +
           0x7d46715e3e8e11c5468b862288b51e5080d2f741f61efda9f10b99503d6183ae) * radix256 +
         0x8d8eec21fc05e146cffc1680dd8d8ad5cb4fd46b355f10c80e1f7a6c41d3af9e) : ℤ),
    nUb := (0x2d8a71863ed06bc42156aa797a90e759c860 : ℤ) },
  { k := 563, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x13c7393a471487c610 * radix256 +
            0xfe436894a92ec541cd993b1eff2f6843125b13ef04c9dd8e46758c1e3b0dca30) * radix256 +
          0x3543e10eb6d56d3415d3a0c4f6204e22bb294fea6c8ad15c1a88fcd1f39a5c1f) : ℤ),
    w1 :=
      -(((0x1f5904fad4c95b8475 * radix256 +
            0x7b89d9f2e7bcd7071424c14187e48693932e0b30fae8db383781256e786f4dde) * radix256 +
          0xc2d2cd30b2db4e7ae5cfb745d3add8f886792455a1e9e22428a8773e2da1dbfa) : ℤ),
    w2 :=
      -(((0x2dec70e570c17f417f * radix256 +
            0x78b7405e00cde694233f558ebbfed6e3a8705078c3a516ac6941ad00b6e4b515) * radix256 +
          0xfa185d49d519836323668021e933591e005734f67bac8c20bb2928cdb3c904ac) : ℤ),
    w3 :=
      -(((0x378643fa8e46429bd1 * radix256 +
            0x4c08f4ede5b589ffdeb38d9b6ba5d3e36500e2b512cd0d96f16b38d99c034d8f) * radix256 +
          0x5be5943fcb8bf528eec66ac855c223ba41e7deb4de5052f7d1806c6f720959d3) : ℤ),
    w4 :=
      -(((0x13c7393a471487c610 * radix256 +
            0xfe436894a92ec541cd993b1eff2f6843125b13ef04c9dd8e46758c1e3b0dca30) * radix256 +
          0x3543e10eb6d56d3415d3a0c4f6204e22bb294fea6c8ad15c1a88fcd1f3989394) : ℤ),
    q :=
      (((0xb91cbc08db4d3be64 * radix256 +
           0x7d46715e3e8e11c5468b862288b51e5080d2f741f61efda9f10b99503d6183ae) * radix256 +
         0x8d8eec21fc05e146cffc1680dd8d8ad5cb4fd46b355f10c80e1f7a6c3def6048) : ℤ),
    nUb := (0x2e1c6ece8f5de9e0c6568fbf3c1eca4cf7ab : ℤ) },
  { k := 564, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x215a460b8960775a67 * radix256 +
            0x31d39803010538238d2137814027ff581bbe94ac9042463e30def8cbc67e99df) * radix256 +
          0x17ea81d84984016822552759c7e449c82e1e1d772c53f0f52a4bd774aa31e512) : ℤ),
    w1 :=
      -(((0x34dcd7ef8202df802f * radix256 +
            0xdada01b29c65022086caab380e99d814a561da4bc8544566f72ffc081acabae8) * radix256 +
          0x5cffc719cdb0fd622da7ddeff24886ce1e9c2c49139bc407c0ee2da2ab759a87) : ℤ),
    w2 :=
      -(((0x4d7141e3fd74de1bc9 * radix256 +
            0x589ae86e9856bcce9d7542fe4a5d81afd3e76d2bc91c5a72ec1db35482364530) * radix256 +
          0x5e4306b943ff48db30173a766191d100c8173f426079adc541accac9bcb9f7ce) : ℤ),
    w3 :=
      -(((0x5da1f6e68309d415bb * radix256 +
            0x35a08316459614f28fce87c5f302f7a0eac68405824419a4310a7ef672bbb548) * radix256 +
          0xbcd388dabb5312e8ba41f9c8f2d04a1848b53e61c43e008e659f41174d816442) : ℤ),
    w4 :=
      -(((0x215a460b8960775a67 * radix256 +
            0x31d39803010538238d2137814027ff581bbe94ac9042463e30def8cbc67e99df) * radix256 +
          0x17ea81d84984016822552759c7e449c82e1e1d772c53f0f52a4bd774aa306421) : ℤ),
    q :=
      (((0x138291e3f8a26825c8 * radix256 +
           0xa90669af9b5fc9fcf9a973b6ce71d8bc89a3459f3811ff28c651033c544c2109) * radix256 +
         0x45154541842cfbfa0b52b6962a643d05f07e0ed1e747d31296a2562e04904637) : ℤ),
    nUb := (0x2eaffc835d9ee9bcbf43780fbb3e98717000 : ℤ) },
  { k := 565, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x18688c6d81ef7cc1c2 * radix256 +
            0x178f00714d0ff037dc6634d69abeafdce32d81d31732cc39193d007c1a744a87) * radix256 +
          0xac22ef92b12f7bd3991e250ec3f847e42281e72fb128fefbab52fceed1f8555c) : ℤ),
    w1 :=
      -(((0x26afb712b63ead9376 * radix256 +
            0x8f16c999a60085c4db2bf90442287f4f3f2ef783801c2a128df39ff8c61dd064) * radix256 +
          0x58204b971f2767c3b1b0681877b053b0b212e544180c7eb87316ba61933fcf21) : ℤ),
    w2 :=
      -(((0x38acae301405bfa5fd * radix256 +
            0xaa666891774427d50420836d85fb3c23a43da02ce4775ab4de65df085d65d7b5) * radix256 +
          0x2fc1c11a0962a2fb704cf91aa4018141c675fe5f068bf055f86fe13c2e70e655) : ℤ),
    w3 :=
      -(((0x4485e4bd7a39ec2b88 * radix256 +
            0xa38ce59303361fd37427b9858b634b779345255d4374cd7ffde79ecf1746aca9) * radix256 +
          0xfaa3eeadeeb3ec9daa0d09c2886eb7257073bf8d9a0a4c8501afc48dbac94906) : ℤ),
    w4 :=
      -(((0x18688c6d81ef7cc1c2 * radix256 +
            0x178f00714d0ff037dc6634d69abeafdce32d81d31732cc39193d007c1a744a87) * radix256 +
          0xac22ef92b12f7bd3991e250ec3f847e42281e72fb128fefbab52fceed1f7c881) : ℤ),
    q :=
      (((0xe472aa5344f30d1b4 * radix256 +
           0x7787c92858f0958cfec5c42da769cf725c0175b068e95dd974b69f7caba985dc) * radix256 +
         0xabfd5c046df7ebf018924309b3b80bcc8f90fe1466e37fbcc7c3bd72c27d1072) : ℤ),
    nUb := (0x2f451e364711adcf83e1f208ff32af5fb748 : ℤ) },
  { k := 566, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x4014056bbbc1fe1deb * radix256 +
            0xdbbf09b1d12d8d5625875c7b0e3519945e0cedfba807590e696cf7cbeaa37c7) * radix256 +
          0xfc6c7d13277265980b8ee8da7a5842386924644b9f8294bf3bca79c27daf638c) : ℤ),
    w1 :=
      -(((0x658fc2280ce2329219 * radix256 +
            0xce422b7dbdb54ed93ded0c1b6bb6135a10a411b72a525283207e4bdcaab56e52) * radix256 +
          0x41c744e690308f613de639cbd33e525149858d1ccd03bffcfe9c8d7893b3ba34) : ℤ),
    w2 :=
      -(((0x94c8f5279c6875b58e * radix256 +
            0xa0829b6e7353ac09201c8fb26028c7be78caa2fa0eb3cdefc2a7c5819b3962d4) * radix256 +
          0xc10000781ca8c29cc632c1069654ccb589f729882f803737978c426e655f69ec) : ℤ),
    w3 :=
      -(((0xb3e3e8dabaae39d3ba * radix256 +
            0x37345d99f0fd0322b14622201d4313a23451972336f5aec31a6e40c48bec1824) * radix256 +
          0xae663ebf69ed024882c323a5c9e5c2e13e00ebba8d3f412892d455603e8f9d97) : ℤ),
    w4 :=
      -(((0x4014056bbbc1fe1deb * radix256 +
            0xdbbf09b1d12d8d5625875c7b0e3519945e0cedfba807590e696cf7cbeaa37c7) * radix256 +
          0xfc6c7d13277265980b8ee8da7a5842386924644b9f8294bf3bca79c27daeaaa8) : ℤ),
    q :=
      (((0x257bbcbc512034742e * radix256 +
           0xc0863ae2a0a27603db949653bad2c1c0cac342d76fd1dcf239e77c5fec0b368a) * radix256 +
         0x455ac7d368be29c9325750f158e61018e06128d12d812b3dc2d213b6179b6f57) : ℤ),
    nUb := (0x2fdbd77f69dc21f498119040173ad5d0ae20 : ℤ) },
  { k := 567, b := 730, Q := 748, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1727cb70aeb8faf892 * radix256 +
           0xd05ea78e43ec80ce91be7b20bd6495bc7824b760bda6c71c88bd0a2810392933) * radix256 +
         0x3e5a94781034c0bd6e06378189702ef2ba21925dcb9d8374b7504282fdc535e2) : ℤ),
    w1 :=
      (((0x24b35511223ad99d23 * radix256 +
           0x59f5996036cb3e1755d4d90d52f059cdc8bbabd80dd224cc3d12579f38613930) * radix256 +
         0x68e4d028f60225a59cc9bcaa30434d62376911a232bbf96e8b7e85ba73e33d9b) : ℤ),
    w2 :=
      (((0x35c3e9bc257b4fdae3 * radix256 +
           0x4134e2e7e57bacc8b0a1966e027c7b6453afe8aaa6fe5627746f0311df9ffc8c) * radix256 +
         0x77157190d63040fad9b8e5c1c3abd80e905b583f0c36460ced944220e1cc0371) : ℤ),
    w3 :=
      (((0x41016c70b4219f55ca * radix256 +
           0x9d53cdf811133c2c61e57679413d6b1600ff466babcb6af0a6436a3f7210eec1) * radix256 +
         0x400532e89b0227e724dd959a4eb7ef72c2927381e23328ef5d50c6cd53d53be0) : ℤ),
    w4 :=
      (((0x1727cb70aeb8faf892 * radix256 +
           0xd05ea78e43ec80ce91be7b20bd6495bc7824b760bda6c71c88bd0a2810392933) * radix256 +
         0x3e5a94781034c0bd6e06378189702ef2ba21925dcb9d8374b7504282fdc5147a) : ℤ),
    q :=
      -(((0xd8b89a07381dea490 * radix256 +
            0x8996f1d1f2debd48c4165dec958bc4115096f477502b5dafb4554d7728280ffd) * radix256 +
          0x2a8a3bb0e5cd64e82ec38528a6d31e6f7d477f44671e75f9d42e43377667b71e) : ℤ),
    nUb := (0x30742bfd6daaa351add7a6a02a25d1b88ab4 : ℤ) },
  { k := 568, b := 730, Q := 748, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x8ec9cf496ad4f3e8 * radix256 +
            0x3c753a84532d82810643bfee5d2eb3fc49c263c8cd293f66b813cc47f5d08417) * radix256 +
          0xf281a1482eb6776cab4464b7c6b720d8a07bb4f54b03a2d1eb579e2a9850f3d5) : ℤ),
    w1 :=
      -(((0xe2506aeb7387285d * radix256 +
            0x780c8fba6a35de5a3ef44da11369c16349d35fdaddd29d8f0345cec85c956185) * radix256 +
          0x3e5a34553149998d0ce3c51ba5622cc3527b1f0589de67f1845b5405c35f69e3) : ℤ),
    w2 :=
      -(((0x14b8b51581279f601 * radix256 +
            0x85d246d7b9e9c63292fb827d9280ec6b883f137e43eca67059a76c1517fb7a7d) * radix256 +
          0x69c664d363f312ab1360a931331c7e26edeff79a45314b12d67d357f2683cedf) : ℤ),
    w3 :=
      -(((0x190db8482c84b245f * radix256 +
            0x1a6b915ab0aa6e7891534bca1cbb43f6275bcf7ca882ccb348bae26f8b5808ff) * radix256 +
          0x59211ed361f07370dfbcadc9a2a2fd157ebb1ea4e8205b2ad82da88bd86fa483) : ℤ),
    w4 :=
      -(((0x8ec9cf496ad4f3e8 * radix256 +
            0x3c753a84532d82810643bfee5d2eb3fc49c263c8cd293f66b813cc47f5d08417) * radix256 +
          0xf281a1482eb6776cab4464b7c6b720d8a07bb4f54b03a2d1eb579e2a9850f36e) : ℤ),
    q :=
      (((0x53869ba208b23475 * radix256 +
           0x3b97553617085bd938b08db2b63b0d670010fc1210a95e284b32028066c4dd6d) * radix256 +
         0x4bd8930d02932220619f6063deab0beab1ff6a103edac51f9903b5db2b0f59a6) : ℤ),
    nUb := (0x310e1f558c96d5a6b4297e1cbaa3ece80000 : ℤ) }
]

private lemma certs_539_568_ok :
    checkFiveDBatch 539 568 certs_539_568 = true := by
  decide +kernel

/-- For $539 \le k \le 568$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_539_to_568_le_620 {k n : ℕ} (hk_lo : 539 ≤ k) (hk_hi : k ≤ 568)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 539 568 certs_539_568
    certs_539_568_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
