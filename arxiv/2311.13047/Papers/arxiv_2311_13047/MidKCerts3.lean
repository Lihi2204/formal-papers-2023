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
# Certified 5D LLL Bounds ($n \le 620$) for $119 \le k \le 148$

Verifies 5-dimensional inhomogeneous LLL certificates for $119 \le k \le 148$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_119_148 : List FiveDCert := [
  { k := 119, b := 645, Q := 663, N := 5,
    uLo :=
      (0x100000000 * radix256 +
          0x77000000000000000000000000005335000000000000) * radix256 +
        0x45008700000000000000000000003ee23586fffffffffffffffe,
    uHi :=
      (0x100000000 * radix256 +
          0x77000000000000000000000000005335000000000000) * radix256 +
        0x45008700000000000000000000003ee235870000000000000003,
    w0 :=
      (((0x3 * radix256 +
           0xa22884195da372d1b77d191eaf430f139fcaf7f42c7b947765ea64d318bedab2) * radix256 +
         0xa3e06669df466786702e0bfdf1c363589362cc0873e8afdbab9e3078d50f5d51) : ℤ),
    w1 :=
      (((0x5 * radix256 +
           0xc24416a9ffa3008efdf8e415b43cc700f924320ecde20ee2e87b880e1fa74de2) * radix256 +
         0x528d0ba1f26732ff39e9a5a5c67d48d415b4eab678fe9e9ff4dbf005ab96d633) : ℤ),
    w2 :=
      (((0x8 * radix256 +
           0x6fc2b75229b7bc6d8381c7e92b6b8cbc9978bbec8abfbfb41e9213d6028e1388) * radix256 +
         0xeec3216ccca4deddc4ed06885a78074c95cbf2f3ddfab1c86ed133242a496002) : ℤ),
    w3 :=
      (((0xa * radix256 +
           0x3348cd7bbcb10808bdec2b54a7ed6a0c476018f87162265d8c8c6a68ef561995) * radix256 +
         0xfd54e83c225f249f41b819bb583742a8bd9e10ba18c31e7d95f85c3a583b6295) : ℤ),
    w4 :=
      (((0x3 * radix256 +
           0xa22884195da372d1b77d191eaf4309d5b08158d0c8108eec85b1586b88f84ec9) * radix256 +
         0x72540a239763289d19700773ffecb28d245a01b81917eb7d65a6993df93c0c07) : ℤ),
    q :=
      -(((0x2 * radix256 +
            0x201b9290a1ff8dbd467bcaf704fc1b7c663bc03bba2c56605c90ca6dc99133dd) * radix256 +
          0x2758a40be4783f9129e8af0052b1e8c57cec591272c4d6008399369909d0bc83) : ℤ),
    nUb := (0x18af3a10b24419bc55157e54d85c3e70 : ℤ) },
  { k := 120, b := 645, Q := 663, N := 5,
    uLo :=
      (0x80000000 * radix256 +
          0x1e000000000000000000000000000a93800000000000) * radix256 +
        0x46c0a8000000000000000000000020826542ffffffffffffffe,
    uHi :=
      (0x80000000 * radix256 +
          0x1e000000000000000000000000000a93800000000000) * radix256 +
        0x46c0a8000000000000000000000020826543000000000000003,
    w0 :=
      ((0x8839215e83b09d15026b4c9870ece9b6aae1bc2423db9186202cc631513067bf * radix256 +
         0x4edd3e7e14744a96ad078b7af28ff8f0de4dec017b907c9845fb83dcd7959ea5) : ℤ),
    w1 :=
      ((0xd7e89a9835576007f03b1648be8b8ef7baa1df410454424e0346b93a118b7a39 * radix256 +
         0x9d02cfc67fb723ab67d70c36fb09834565b14ad729c14ea9b8632582229e87cf) : ℤ),
    w2 :=
      (((0x1 * radix256 +
           0x3c4ce6af520b3cbd49c5ab5f1c85d3dbfd9f559b342cc5b4add3c724c75c0327) * radix256 +
         0x2693695ace9b4d20ff3ee9d77f083fcc1ce20e3d037144193eb7925dc3e4cf08) : ℤ),
    w3 :=
      (((0x1 * radix256 +
           0x7e6d410ebe2e706f48d1170b8d27b885e5860bf2bcca6c095f7c91359078031a) * radix256 +
         0x4173d8cde3d140264c1425c102658d12391b508c3f76b3526de5f530c6b9cb69) : ℤ),
    w4 :=
      ((0x8839215e83b09d15026b4c9870ece954673c54dfe111abe3ba653de202cd2438 * radix256 +
         0x9f8d67f0f3bbe88f80483b3d472336e91058eaa110d2fd7f8debba508a24ff05) : ℤ),
    q :=
      -((0x4faf7939b1a6c2f2edcfc9b04d9ed26b7cc69a2793453d1755d044d1cd6c3b33 * radix256 +
          0x5bb7fe5dd01afc8ef64e2f5ff195adb33a2a81a2d284cd6fe20a137b2bc2b819) : ℤ),
    nUb := (0x1a2c7310834628e04b6a86889e000000 : ℤ) },
  { k := 121, b := 645, Q := 663, N := 5,
    uLo :=
      (0x40000000 * radix256 +
          0x7900000000000000000000000000158180000000000) * radix256 +
        0x48884d000000000000000000000010cd4b31fffffffffffffe,
    uHi :=
      (0x40000000 * radix256 +
          0x7900000000000000000000000000158180000000000) * radix256 +
        0x48884d000000000000000000000010cd4b3200000000000003,
    w0 :=
      -(((0x6 * radix256 +
            0x4961b4ace02623526fe7b6550db3f861043d10f4cfa818eb2883a190a57bce7e) * radix256 +
          0xaefa8d0ab3dcff7818a84d7f46777c346c225c649f53f02df18d8329e449f356) : ℤ),
    w1 :=
      -(((0x9 * radix256 +
            0xf6cf40fd7296b42e41538d9325b7752c141dbeee2bbc3a7c613a88c85db2ad1a) * radix256 +
          0xc26d9ecd02556de5a7adb8170dfb3b5716144cba9198d025d8c391dafca8b26c) : ℤ),
    w2 :=
      -(((0xe * radix256 +
            0x98de55f3dd58ff78e0589f25f3a7de86ef4337a66030c4b1c92429b3a64bae81) * radix256 +
          0xa0b0b64f4c5fec1914b35ffbb33bf1ed03fc538782038a71471cfc62fd443d5f) : ℤ),
    w3 :=
      -(((0x11 * radix256 +
            0xa61b043de68b0a0a1308ce974e8b80546d931e0146409062cf5ef2cb660f4841) * radix256 +
          0x137e1af4c95141b27e3e5eefdbb91ae6ab31eb1063eedffa2710abc73243d2f2) : ℤ),
    w4 :=
      -(((0x6 * radix256 +
            0x4961b4ace02623526fe7b6550db3f61c8e08bb12bbd40299a013a1499f008b0d) * radix256 +
          0x727233c16b244828987cfa0d514e4f0528d6e247e3dc37ca044519c25facedda) : ℤ),
    q :=
      (((0x3 * radix256 +
           0xad6d8c50927090dbd16bd73e180489dc85787d6fe263cf5c774c5d79745c1416) * radix256 +
         0x8798b32f527ea9b9eb5387f88456e18673da9d5bd427c63b74945e3f453a80f4) : ℤ),
    nUb := (0x1bbd37a5265eea5e1c9e59e605618a90 : ℤ) },
  { k := 122, b := 650, Q := 668, N := 5,
    uLo :=
      (0x400000000 * radix256 +
          0x3d000000000000000000000000000577300000000000) * radix256 +
        0x94af0c0000000000000000000000115ce5d23ffffffffffffe,
    uHi :=
      (0x400000000 * radix256 +
          0x3d000000000000000000000000000577300000000000) * radix256 +
        0x94af0c0000000000000000000000115ce5d240000000000003,
    w0 :=
      (((0x27 * radix256 +
           0x7f38e0b6e226d4ac65060a5647f7c034e9aecac04f9b99b3c0642bfd0aac3930) * radix256 +
         0xa6b2a82d7f965d2b2627841743c4b77e266f79eef786cb8d64193296749ed3f1) : ℤ),
    w1 :=
      (((0x3e * radix256 +
           0x99e87207d243b1db66071dbd0b2636f7f862975d4b2b034b2a4b629e9e30f83d) * radix256 +
         0x8f5da9ff027dfc001060488804ba55d32005beeabcbb40d9d143db2e64b2e712) : ℤ),
    w2 :=
      (((0x5b * radix256 +
           0xb587e5d5f389daa18cc6460a5a4be9a0a5b91b4c2ad65c5e91a63b6d4ded64a4) * radix256 +
         0xe62b8215aab2d9829bfd3b04a28bf1de0ccccec1e76b67b27a87857067f36581) : ℤ),
    w3 :=
      (((0x6e * radix256 +
           0xe1ca12f6c68161bcc05696912c97459301eb8b548c1912df4cb7bda979f25c4c) * radix256 +
         0xcdc444141520b92af58613e3997c5340a4fd16d829c64ff77fccefa6088e0b15) : ℤ),
    w4 :=
      (((0x27 * radix256 +
           0x7f38e0b6e226d4ac65060a5647f7b9157c8f4ba8fc0c4f7c16b6aae585f733ac) * radix256 +
         0xcb6d94d6feec2b908611d02e1f9244bd8be71b31838dae38fcacb5d568ad7ebe) : ℤ),
    q :=
      -(((0x17 * radix256 +
            0x1aaf9150f01cdd2f01011366c331cb1e666cdfd9b58a70471001e3f560e4d3ad) * radix256 +
          0xf18b6f6305edebea1f2bf7d933a2d8500e616e8ff90abca10ebe9c5c2f4f13d1) : ℤ),
    nUb := (0x1d625bc89149c9cb433f1e573516a800 : ℤ) },
  { k := 123, b := 645, Q := 663, N := 5,
    uLo :=
      (0x10000000 * radix256 +
          0x7b00000000000000000000000000058e3000000000) * radix256 +
        0x4c2e630000000000000000000000047c04581ffffffffffe,
    uHi :=
      (0x10000000 * radix256 +
          0x7b00000000000000000000000000058e3000000000) * radix256 +
        0x4c2e630000000000000000000000047c0458200000000003,
    w0 :=
      -((0xb47f8162fa8e1318c3f7894864da5fb11997d50db1276d3ad3c4c62b9580f28c * radix256 +
          0x3e7730151804790d2bb914e9704cd5b0b5951f9b19e7e4117aa82a9dbe0e9d18) : ℤ),
    w1 :=
      -(((0x1 * radix256 +
            0x1e1529d075b6d152b5d72769819a851ed8d4f53962b200410e0b8bb2a1ec9f95) * radix256 +
          0xdf038ab5bae7100f4b48e3b1a66f480e98a23e94e27b558241f924c62e8cee5b) : ℤ),
    w2 :=
      -(((0x1 * radix256 +
            0xa31a8149140ec00af2c5ed999ad8c72c23c3668ed07090dd4e4780a0793b754b) * radix256 +
          0x5c5b080feed419b6dac4b851b19e27494e131fd202b0ea18aa94a02882bd104c) : ℤ),
    w3 :=
      -(((0x1 * radix256 +
            0xfab8de25fcca078f545f8010e219e3b328e222fc6150d843e78b5bb2ff8581ee) * radix256 +
          0xc5297b9413a7d31c249238c0e4ff9cd2896abd92d01945c1c004075de4c1d60d) : ℤ),
    w4 :=
      -((0xb47f8162fa8e1318c3f7894864da5fa0d32268da318fe1cc2e7e083807fb7d7a * radix256 +
          0xfeb5d50461367557268ece2ce436458b176bbc84d8eba814a808b6485c18a5b5) : ℤ),
    q :=
      ((0x6995a86d7b28be39f1df9e211cc02d199feb75c72af8f682cc49a3a916c7271b * radix256 +
         0x1c2e9d8e2263025f35ef1aa3c65341b08a3a0f7d41a34a54d7de2bf315617119) : ℤ),
    nUb := (0x1f1cba9489c6848241ac8c1e2bae7b30 : ℤ) },
  { k := 124, b := 650, Q := 668, N := 5,
    uLo :=
      (0x100000000 * radix256 +
          0x3e00000000000000000000000000016958000000000) * radix256 +
        0x9c19e8000000000000000000000004a1b7368ffffffffffe,
    uHi :=
      (0x100000000 * radix256 +
          0x3e00000000000000000000000000016958000000000) * radix256 +
        0x9c19e8000000000000000000000004a1b736900000000003,
    w0 :=
      (((0xa * radix256 +
           0xd36364d119070f31845cf34ee48fe9a1f18a8ce56e22772a8e5dfc7149771f98) * radix256 +
         0xa70bf3c575c4538e7083f2a14c18d621f43ef4aa00d3959eeebc274ef6beafc) : ℤ),
    w1 :=
      (((0x11 * radix256 +
           0x288be4f6391e8496c9786d89433232e4ed134ec85dad70d61f3f8aca27f25947) * radix256 +
         0x6e5c4298c7db9b8deb440d68483761685185990b78dece5b5df7b85ffc1fd86f) : ℤ),
    w2 :=
      (((0x19 * radix256 +
           0x22f6d97ae849cfc392c96d7889cd70e024966bc3baa7b5b262750735467a5a4d) * radix256 +
         0xef55e6fe4c483bc63183bdf0a448befd7e894529ae370c977a22862817e18a26) : ℤ),
    w3 :=
      (((0x1e * radix256 +
           0x64453d2901081ef9d1cd3df0976ada5ee9a5039d13142b505cd60c2c568653f6) * radix256 +
         0x8277d43ff580016fdc0ab1b2621a4ba8dbc65dbcd4854ed26f5872103e781a0e) : ℤ),
    w4 :=
      (((0xa * radix256 +
           0xd36364d119070f31845cf34ee48fe924ff657df71e83b4e7db4d8a6f3f9f86ba) * radix256 +
         0x7cb0a496fac17e95eb4a65df5f9ef2204bb7f7e4cc9f3200966bc8d8801b3106) : ℤ),
    q :=
      -(((0x6 * radix256 +
            0x5528802520177565451b7a3a5ea284a4bb2585257153f75eab07bd50e1bdba89) * radix256 +
          0xd5333d76f88205059b77b1090074b8a5189f9552b94fb3c853c97e43ceae10d2) : ℤ),
    nUb := (0x20ed36703cee70a35819507ecefc0000 : ℤ) },
  { k := 125, b := 650, Q := 668, N := 5,
    uLo :=
      (0x80000000 * radix256 +
          0xfa0000000000000000000000000002de6000000000) * radix256 +
        0x9fe692000000000000000000000002642aeb87ffffffffe,
    uHi :=
      (0x80000000 * radix256 +
          0xfa0000000000000000000000000002de6000000000) * radix256 +
        0x9fe692000000000000000000000002642aeb88000000003,
    w0 :=
      -(((0x12 * radix256 +
            0xcaae4cdf51eb03ab7c6584438f965db3e13bb0b47f30b41341e037af24d7bc79) * radix256 +
          0x531cc1f267e8db396915739de6904c6e3f9c04abc3eddfde69900bb9465a0aed) : ℤ),
    w1 :=
      -(((0x1d * radix256 +
            0xc8bfaf2e452c50c8ec6584ada3191eedb3ad35b50481f1eb9440f531e004d52a) * radix256 +
          0xfe5f24c32d2eee393a43520832dc69a341618ec57ff0b02d02934a7c770c322d) : ℤ),
    w2 :=
      -(((0x2b * radix256 +
            0xa20e1775f47e04bf80cd64fc05ecf62813f582510182920683590dcb89c2d82a) * radix256 +
          0x8877db7c8cd65d15486508891317a36ca52825c4b362deaeb1cb930ec25ecdb4) : ℤ),
    w3 :=
      -(((0x34 * radix256 +
            0xc149e12c3a2b80dc047de232c7f4213b1f95f08c4859579fe7523bcf572cf612) * radix256 +
          0x4f6e83ac32ebf1fa273687dd04f19f186cef5852f480970f64bd3dd895231eb3) : ℤ),
    w4 :=
      -(((0x12 * radix256 +
            0xcaae4cdf51eb03ab7c6584438f965d476fd9fabce3f3c8a699487cfb8eb7043c) * radix256 +
          0xbf4ee386cc546bf4815357e75da919e81ca4e90acc12aedf41412e28659be6a1) : ℤ),
    q :=
      (((0xa * radix256 +
           0xfe11624ef3414d1d7000006a1382f5302698b6503d2cb73e706a33900064288a) * radix256 +
         0xebeffbf41fa63f9801ff495602660b60be3a6dacc396388595b5b7b2491f3409) : ℤ),
    nUb := (0x22d4b93e9771ac2b75c9bbd238706950 : ℤ) },
  { k := 126, b := 650, Q := 668, N := 5,
    uLo :=
      (0x40000000 * radix256 +
          0x3f00000000000000000000000000005d4500000000) * radix256 +
        0xa3c2e40000000000000000000000013bf90227fffffffe,
    uHi :=
      (0x40000000 * radix256 +
          0x3f00000000000000000000000000005d4500000000) * radix256 +
        0xa3c2e40000000000000000000000013bf9022800000003,
    w0 :=
      (((0x40 * radix256 +
           0xab37bf55c55c6c9bb270f785bd950942daa85b128f4e378e2797f646045ee7e) * radix256 +
         0xa59bb2689365691d5b0b3595c2aa20f5dd5eb560b33340a1de96055330679d9) : ℤ),
    w1 :=
      (((0x65 * radix256 +
           0x80fc894fbfcf52fb079bb9d58d411e50bf3598912089e85e4791c0c2d0b9fad7) * radix256 +
         0x85496901e05107d615f65cfc877994d3a41ecf8e22aa206d859dcb4d648dd6b8) : ℤ),
    w2 :=
      (((0x94 * radix256 +
           0xb3512e73fc845d0eca89a976f90cdf0a8c212018fd2b818faf19257ff6ab1205) * radix256 +
         0xe34361ca58ccf4132091f3e6449bb4ff3e6555abd68f4f94551fe87ea09bbb37) : ℤ),
    w3 :=
      (((0xb3 * radix256 +
           0xc9beaef979ce2a4840a773d6b9eebe579310699fbd45610f37cc2dccdf0f3c72) * radix256 +
         0x733a489da3651fed7aa16342e71c7de93b0dd2f35b6fc59e03a76fabb2ff64aa) : ℤ),
    w4 :=
      (((0x40 * radix256 +
           0xab37bf55c55c6c9bb270f785bd94fdb648ee14e0328ab1e6851940649d2ea9e) * radix256 +
         0xa06121b736ed449f0d815af80a2e092dc1c480288b1e5412ec9944717cdf30ef) : ℤ),
    q :=
      -(((0x25 * radix256 +
            0x76490d5a63798c314c74aa5d31682700629026c539e6e89a67b649d1f386080d) * radix256 +
          0x75d5f13062073e36d27b324d53ffb9138a51412201a6b1a4a0a325bbe7166648) : ℤ),
    nUb := (0x24d4348d6050fd60879eebe4a1a4f800 : ℤ) },
  { k := 127, b := 650, Q := 668, N := 5,
    uLo :=
      (0x20000000 * radix256 +
          0xfe0000000000000000000000000000bd820000000) * radix256 +
        0xa7aefe000000000000000000000000a30cb441ffffffe,
    uHi :=
      (0x20000000 * radix256 +
          0xfe0000000000000000000000000000bd820000000) * radix256 +
        0xa7aefe000000000000000000000000a30cb4420000003,
    w0 :=
      (((0x58 * radix256 +
           0xd87c928b8a63d6b0fd99178c409e2e9c9e5095989e1f4d24c077e7bfa8114c0d) * radix256 +
         0x9b493cf5d97627099b5076ca7fda7af300b68f1f3febcfe18d898e2ee4dadf7a) : ℤ),
    w1 :=
      (((0x8c * radix256 +
           0xd1288b60ebecb807fd1bc57c28eda4807be9170a7e6dbe4282e56dc90ca3872c) * radix256 +
         0x62ae10adf464f7b0c8d56b51edc6930f2e38869b9623e110ac90b63aed85713b) : ℤ),
    w2 :=
      (((0xce * radix256 +
           0x4b0ffdc750388d796c5ec922186c477d754b3bfb65310353181284bc18958d7b) * radix256 +
         0xc4eba9e777eb865d9c03338402ef0f31967860102d5f6ad058e4470ebe31841b) : ℤ),
    w3 :=
      (((0xf9 * radix256 +
           0x6bd8b01e2ff57b46dbef461305b99688dcd7732d26c97c04ee6d39056b17baae) * radix256 +
         0xc2bfd3bca97761bff953563913c9d0b902f2124508c3ae32990db05532af4221) : ℤ),
    w4 :=
      (((0x58 * radix256 +
           0xd87c928b8a63d6b0fd99178c409e2e1c70f4ecfeb63131801ede363c2ad2b43a) * radix256 +
         0x40ea868e7ca581a777dab94edab26d60142774652db7bce90e25f15f8c0d90a2) : ℤ),
    q :=
      -(((0x33 * radix256 +
            0xf8abf8d56188e156ff82adefe84fb44f49909c64d24291f4749b4d670d1d650e) * radix256 +
          0xe920efd5a4ff557a7c71a973ef51cc43ba10e57793d5793e687d89672340d8a1) : ℤ),
    nUb := (0x26eca1c517a92dd245fda37f5433e5f0 : ℤ) },
  { k := 128, b := 650, Q := 668, N := 5,
    uLo :=
      (0x10000000 * radix256 +
          0x40000000000000000000000000000018100000000) * radix256 +
        0xabab00000000000000000000000000541de81ffffffe,
    uHi :=
      (0x10000000 * radix256 +
          0x40000000000000000000000000000018100000000) * radix256 +
        0xabab00000000000000000000000000541de820000003,
    w0 :=
      (((0x31 * radix256 +
           0xc21b28e08054b49faefcaa93f796f74c58e763f6b85ad9d89368628a2286fa3d) * radix256 +
         0x5aaf0898c3184a830e3ce94e34b1e9fcff9409824424c3842f80002872f02e6b) : ℤ),
    w1 :=
      (((0x4e * radix256 +
           0xdd6ba505c09c68788b30540368a796514e9be3d1b6f31a8e98abe2d4f67f764e) * radix256 +
         0x2f6d870e58ad73aa08d8556267faf28c9945c7246254220a61d254bf493acaf1) : ℤ),
    w2 :=
      (((0x73 * radix256 +
           0x88f766c3609a77db441da120ced916e8c96150be1885a89b0ad1e1a84f3370e5) * radix256 +
         0x10d14751d4acf155bf88626271c4955c365e395b08825cb15829941d4842b591) : ℤ),
    w3 :=
      (((0x8b * radix256 +
           0xb06284a3ce6b482957ac788c30cd00fe2fb93e34a405a4b0669d48c1c3b78a2a) * radix256 +
         0xefb1fbe5cdf7e312d8f3943877bb85f7265921d06ce00947e2cf11737bff9427) : ℤ),
    w4 :=
      (((0x31 * radix256 +
           0xc21b28e08054b49faefcaa93f796f728744d78c5f7da78a5257480aa3788a5da) * radix256 +
         0x42d44870802108d3c33a8f712249b5985f368275281f5e68b71514d5af5a42a2) : ℤ),
    q :=
      -(((0x1d * radix256 +
            0x1b507c254047b3d8dc33a96f7110b0a3829848c97d9d4cf4fea60be08428d610) * radix256 +
          0x77cefbbb6ac5fb365b80f276e49e9758a6a14bf26ceed29c6adbdb0aa94efde2) : ℤ),
    nUb := (0x2b5d162672e7ceaeb0c1f00000000000 : ℤ) },
  { k := 129, b := 650, Q := 668, N := 5,
    uLo :=
      (0x8000000 * radix256 +
          0x102000000000000000000000000000030e1000000) * radix256 +
        0xafb70a0000000000000000000000002b629476ffffe,
    uHi :=
      (0x8000000 * radix256 +
          0x102000000000000000000000000000030e1000000) * radix256 +
        0xafb70a0000000000000000000000002b62947700003,
    w0 :=
      -(((0x30 * radix256 +
            0x886d2aebc351584c5de5e0c10ec76b77cde6107709e8f7c3db3b196c61a475e5) * radix256 +
          0xd55b9599e255a5e15fed6ee144b9c843ac45bb82be7774387e63832f4dbc993e) : ℤ),
    w1 :=
      -(((0x4c * radix256 +
            0xec3fffa061eb7893784b0a8794564a4b409431d97522f838a5b7ecccb6ce8ca0) * radix256 +
          0x320b08461e1d906bc11ba22b7121bdcaa612c908465f634dd1eabb011f960a53) : ℤ),
    w2 :=
      -(((0x70 * radix256 +
            0xb09ff338954314f815a158b89a5d0d833029314251d7d8bbe05d24129876ff69) * radix256 +
          0x281c2a304806cab972f0fe4d3d66b1fda8a8ab4d06fd6b07678a4c5e42eb548e) : ℤ),
    w3 :=
      -(((0x88 * radix256 +
            0x3fc65359c115a7da13622d6ffc1373cc12825ff8ae76d4a411ac88ce732d54ef) * radix256 +
          0x9460a96f1e23918b9b88eadbd246e4e04c28c48de4b54561bba6ccf9b5a35b31) : ℤ),
    w4 :=
      -(((0x30 * radix256 +
            0x886d2aebc351584c5de5e0c10ec76b664cbbed26d37736c63a3eb88edbfb6fb1) * radix256 +
          0x840a669e446a39a46cb8cf09c9747a00257d38cf6d887f56334949f1844f46ff) : ℤ),
    q :=
      (((0x1c * radix256 +
           0x63d2d4b49e9a20471a6529c6858ee77cb0dcefbd5b82d34872076ba677770d43) * radix256 +
         0x28e7b42c1f4498c8eb4a2159a5f1694d56cf1e1f9dc2f4e3bf87e8d8812e1331) : ℤ),
    nUb := (0x2dca97b4efc9048f30de87e1afc6c1c5 : ℤ) },
  { k := 130, b := 650, Q := 668, N := 5,
    uLo :=
      (0x4000000 * radix256 +
          0x4100000000000000000000000000000634700000) * radix256 +
        0xb3d33c000000000000000000000000165f16dbbffe,
    uHi :=
      (0x4000000 * radix256 +
          0x4100000000000000000000000000000634700000) * radix256 +
        0xb3d33c000000000000000000000000165f16dbc003,
    w0 :=
      -(((0x4f * radix256 +
            0x5c63b25e65360462544cfa7c5e3c19cb9caf215e84cdc31045ae5a1fbf92d6f6) * radix256 +
          0xc25e1e36c74a5b809b9195929f607a22098c829cbb4dc749ecfa4c25275967b2) : ℤ),
    w1 :=
      -(((0x7d * radix256 +
            0xc8b72550e151b12d18e2f949efddc8108c5786d4fb41e0b989d940fd262876c1) * radix256 +
          0x5a0fcea0b53e5e5060ed9d7b045b75c0efe244052c1137feacf459de52f0c414) : ℤ),
    w2 :=
      -(((0xb8 * radix256 +
            0x45320799068d246fcf43999b974faa9c65858f53f77f1fabda0091b431e6efc6) * radix256 +
          0x16ad8b82d0504c8941c2c8c45c107dbfac8140273f03af161b5d46ee063571e) : ℤ),
    w3 :=
      -(((0xde * radix256 +
            0xcb50de6ee3fe9ee9da2b04babc1dbedc50805b24fd98c5504a223757938aaf38) * radix256 +
          0x9ed9f793d121d2bfeeec6ce4151dd380de62edd5350b625347f7d92c2645499c) : ℤ),
    w4 :=
      -(((0x4f * radix256 +
            0x5c63b25e65360462544cfa7c5e3c19bd4ce3cafd1d457bba7822eeea81d8980c) * radix256 +
          0xa6dc0cc39087f4a5c1b365674103df97e042839a9cbeab01559e4071e1f132f9) : ℤ),
    q :=
      (((0x2e * radix256 +
           0x6c5372f27c1baccac495fecd91a1b568100fceb46d6a5b7370075dbfd9cc90b3) * radix256 +
         0xcd85ee03bec2bdfa7330654f488b063efe1572e6ecdee7d95095d2583856829e) : ℤ),
    nUb := (0x3055b02a43567e3f230b87489073c97c : ℤ) },
  { k := 131, b := 650, Q := 668, N := 5,
    uLo :=
      (0x2000000 * radix256 +
          0x10600000000000000000000000000000c99e0000) * radix256 +
        0xb7ffb60000000000000000000000000b8877e07fe,
    uHi :=
      (0x2000000 * radix256 +
          0x10600000000000000000000000000000c99e0000) * radix256 +
        0xb7ffb60000000000000000000000000b8877e0803,
    w0 :=
      -(((0x11 * radix256 +
            0x4f5a54bbb6de80f3c326917304903f1e3313025051099e37c72b06b23fadc0d4) * radix256 +
          0xcdebdd353d67b83b2b47036907280f762782035323183bcda1c66ce80874a610) : ℤ),
    w1 :=
      -(((0x1b * radix256 +
            0x6f8731c7641e297b4a8a93adfc4caa6b19538fa0b92e4246e834d4b20d9827be) * radix256 +
          0xcc248dabb81fe710d3b84449bed311b6a94e9f73b8755f4b8b7bdc4a870b4cb2) : ℤ),
    w2 :=
      -(((0x28 * radix256 +
            0x31485e97d0ee3ddc00ecfe59259eaf75316eaadbdadc24b5e9d9eebe93a5454c) * radix256 +
          0x3b1823cd4482f9984186804f6d126ad326d802891b36b72f7eedbae5a19dee2c) : ℤ),
    w3 :=
      -(((0x30 * radix256 +
            0x9861581156457827aa89f3ce9b20349c90d85d2bfbd34751c69702ad01ba24a7) * radix256 +
          0xcbacec8fcf1762b75acbd9dabf8815e28397f3307420c9a75d425238d8688a6a) : ℤ),
    w4 :=
      -(((0x11 * radix256 +
            0x4f5a54bbb6de80f3c326917304903f1ca3818e7132e27c2e06d835a5207d2ecd) * radix256 +
          0x9a6340f69261fb4128abe9e625a19435fcbb497a9e80c103cd47d3f843821a5) : ℤ),
    q :=
      (((0xa * radix256 +
           0x202cdd0bad3fa8878764023af7bc6c15b95b74c98fcfbfa075543542d053cf71) * radix256 +
         0xf2078dd39c925422764ca30db3d77638f0acdcc921f28aacb293a2004ecca8c4) : ℤ),
    nUb := (0x32ff89b384954768de4ab9da44935e2b : ℤ) },
  { k := 132, b := 650, Q := 668, N := 5,
    uLo :=
      (0x1000000 * radix256 +
          0x420000000000000000000000000000019968000) * radix256 +
        0xbc3c9800000000000000000000000005f1b938ae,
    uHi :=
      (0x1000000 * radix256 +
          0x420000000000000000000000000000019968000) * radix256 +
        0xbc3c9800000000000000000000000005f1b938b3,
    w0 :=
      (((0x6b * radix256 +
           0xf7b0990a93631f3fb95b1f965a36fa725370f3474418cf4f78eb0f375871c4b8) * radix256 +
         0x589770ba1743d2eb245c31b18988d2c036f8f9b2a35226edf26eba55519ba750) : ℤ),
    w1 :=
      (((0xab * radix256 +
           0x1fdf362ccf4be7b7e67d410087fa2f2fc0f725a713857249b67410ce0fae2203) * radix256 +
         0xbc2c7172f2d7787deb14140e9530fd99e82d73be9c791f3bca9b6b6ee5f03002) : ℤ),
    w2 :=
      (((0xfa * radix256 +
           0xb15f53241c07af4ad0d73c2f5f90dc1d33bd7d53ab2b42dac0b74c15422ca214) * radix256 +
         0xfc70f7d9d8319425ba88113739886fb398080f0f02fa7535b63d60152cb0838b) : ℤ),
    w3 :=
      (((0x12f * radix256 +
           0x1a6b577215ed0facf27ea7fcc7276c9944134cde08f90b1b5b666349dc612628) * radix256 +
         0x40266ba6cb9ad9eb1e7611f4c55e510176e1ea7ad5bf36e683a4e35c85d4f66c) : ℤ),
    w4 :=
      (((0x6b * radix256 +
           0xf7b0990a93631f3fb95b1f965a36fa6d7553cd7a7d0eda4c4287df3eb264a313) * radix256 +
         0x69962d755b3348ba04744e6445b69ec453af95ec71e695db703a9d902e7dd2c0) : ℤ),
    q :=
      -(((0x3f * radix256 +
            0x282e9d223be8c8782d22216a2dc3373498f457c34acd12457470f88827e317b7) * radix256 +
          0x83916abf8ac3b98beb241f5854824012f260bf0bdcf66ca478da06a7cc1e3fb3) : ℤ),
    nUb := (0x35c957cee9dfee4f76208d8cfca67e00 : ℤ) },
  { k := 133, b := 650, Q := 668, N := 5,
    uLo :=
      (0x800000 * radix256 +
          0x10a0000000000000000000000000000033f4000) * radix256 +
        0xc08a02000000000000000000000000031020cad,
    uHi :=
      (0x800000 * radix256 +
          0x10a0000000000000000000000000000033f4000) * radix256 +
        0xc08a02000000000000000000000000031020cb2,
    w0 :=
      (((0x9 * radix256 +
           0xb87ec409473276e6e751a414bb1ac94a6ac15c8eaf6663631bb02e8ed9071a4e) * radix256 +
         0x8529dfd453cef73f9cc5b7f4c970b3b949d9b54997c17069fb89d085fd247f69) : ℤ),
    w1 :=
      (((0xf * radix256 +
           0x682bea2638c47dc7efd90f1cdd86079264d5923e0556e15a4a3fdbc9468a32d3) * radix256 +
         0x8013eb32abc3c381c9473f26e08a9b56745a8dc65574ad71917b401178d65627) : ℤ),
    w2 :=
      (((0x16 * radix256 +
           0x921b5bce363c229b3781756483a0a1e1a4180d8cc4ef30fddbb58d1c9dfc4bad) * radix256 +
         0x1a89f19fe02f2e5df2de5e504fff7ee35ebb1ff0750672deb5986f45b93aecc2) : ℤ),
    w3 :=
      (((0x1b * radix256 +
           0x4a16d51149b2bf5bee42477ff5b63e26586f5ed5587be78f30c546a44b29737c) * radix256 +
         0x734808a3808e5a0a88f6924d39f43d8121810f7e5cbaced907ac5c9d30bc918c) : ℤ),
    w4 :=
      (((0x9 * radix256 +
           0xb87ec409473276e6e751a414bb1ac94a32a8cd8d4e862884b5b85e5283ec2c3a) * radix256 +
         0xaaea0c51986fec75596ade513a7f94b0e9217ebe4166bceaa85738f94c2c0b5f) : ℤ),
    q :=
      -(((0x5 * radix256 +
            0xafad261cf19206e108876b08226b3e649bf2890e1db934d08fb74c05ddec9d70) * radix256 +
          0x3791d384fd4b6e0959f0792794c89700d06fbbc9e5bf88fd0649a25955a5e4f6) : ℤ),
    nUb := (0x38b457833f930a12054a0af23cbf6108 : ℤ) },
  { k := 134, b := 655, Q := 673, N := 5,
    uLo :=
      (0x8000000 * radix256 +
          0x86000000000000000000000000000000d2f2000) * radix256 +
        0x189d0280000000000000000000000000327ec8aa,
    uHi :=
      (0x8000000 * radix256 +
          0x86000000000000000000000000000000d2f2000) * radix256 +
        0x189d0280000000000000000000000000327ec8af,
    w0 :=
      -(((0x578 * radix256 +
            0xaaaae6d1dd0d53ae3220cb24d894a8dfb677f65c7f81fe7245c58206d9a2d7f9) * radix256 +
          0x58e83265b3b3b64c1907f85d77a17143f278b8e0c7cfd7f82545a850a2540ade) : ℤ),
    w1 :=
      -(((0x8ac * radix256 +
            0x10fddec60b4db1968b08769c9b0c5878fae12f17407591d6b756993517341c6) * radix256 +
          0x2edf20ba1734658272774bb9a681f793bb26acca24bafd5e94bae03545343a2c) : ℤ),
    w2 :=
      -(((0xcb4 * radix256 +
            0x3f4e9bf206b00e950d04e7892387ca9a03c3481ca27393e3016c5e1d4c01eb7f) * radix256 +
          0x282a12df5bafb99c4468f75e986f53eb2e2cfaa00a5ba8a379a7aec6e1addc47) : ℤ),
    w3 :=
      -(((0xf5c * radix256 +
            0x2b20e894ddd192cfb103e7ff4b0a59106eefe9fac555dfbc6efcb8c9bd4522eb) * radix256 +
          0x5a26ae36dcc31f97522dc063354ffee3f4efbc6af5500a8ba3909b27d54cdd35) : ℤ),
    w4 :=
      -(((0x578 * radix256 +
            0xaaaae6d1dd0d53ae3220cb24d894a8cfecffb6e86ca57811fabfe84e72182afe) * radix256 +
          0x729b82409a5abcb21c0fd3b3b92da55e33e0783e5a04dfafabfa96f428a94eb0) : ℤ),
    q :=
      (((0x333 * radix256 +
           0x5664f71a83a7876b368fbc44f11c24c6780ebf47fd46778710e6a20f0e2365de) * radix256 +
         0xa26ea038e05405c1b78fdebb33bd2431a2b2b50ba4fdbbf4107a74db7dfc4ab) : ℤ),
    nUb := (0x3bc1cf9839287eea5571085506ec6454 : ℤ) },
  { k := 135, b := 650, Q := 668, N := 5,
    uLo :=
      (0x200000 * radix256 +
          0x10e000000000000000000000000000000d61a0) * radix256 +
        0xc956ee00000000000000000000000000d0105,
    uHi :=
      (0x200000 * radix256 +
          0x10e000000000000000000000000000000d61a0) * radix256 +
        0xc956ee00000000000000000000000000d010a,
    w0 :=
      (((0x39 * radix256 +
           0x5e88a5bc45f2a103a1d85e6a0fe6cfe6a027f57547653e1c788383f9603df94e) * radix256 +
         0x14d2d4b1c6331bec886d8f3c8bd3fbb98de994c09f676a7ef6c36785a41b0648) : ℤ),
    w1 :=
      (((0x5a * radix256 +
           0xed9af54784e2ba1380f1ffc0ba1c12747cc2c8e3752b0df8864087107e9885ee) * radix256 +
         0xcdd6082b2086e2edafbcf6c2b30cdd1b425f4da7df477bd7f74e2b51c11e8e75) : ℤ),
    w2 :=
      (((0x85 * radix256 +
           0x35134d45092acc4123a47be5c7c8f6777e3e788b32bd6b9dd4b0ac70df05b380) * radix256 +
         0xe215e0d6091d301c4bbd8e863884975f3c90fdb6ec40e1e2f2ef48d3ee3dd53b) : ℤ),
    w3 :=
      (((0xa1 * radix256 +
           0xe5019b46645fcb9264816d47ab44b00278a0c3cbd7c86ef912963ff030b8d48) * radix256 +
         0x45c550f9b9d696f30f25481cd5ae49ced4c076d62a025cd2ca7146d52999a7e8) : ℤ),
    w4 :=
      (((0x39 * radix256 +
           0x5e88a5bc45f2a103a1d85e6a0fe6cfe64d63c4f57017cd77266255e5dbfe183b) * radix256 +
         0xfa1bf76d7fc7c9e69cf41a5c3ef1d931fac9cd329180abb65a8c843bdd6dcec3) : ℤ),
    q :=
      -(((0x21 * radix256 +
            0x8f124f8b3ef0190fdf19a156aa3542b8c0f14b03c13cdaddf2eee3defcca8563) * radix256 +
          0x7dfff0abc1dcc10d95884b7988b8b163dafb9af46c28d15965875f1e2358eb89) : ℤ),
    nUb := (0x3ef310cf9e6c5cb8ee59b185f20d52b4 : ℤ) },
  { k := 136, b := 655, Q := 673, N := 5,
    uLo :=
      (0x2000000 * radix256 +
          0x88000000000000000000000000000000365200) * radix256 +
        0x19bad6000000000000000000000000000d6489,
    uHi :=
      (0x2000000 * radix256 +
          0x88000000000000000000000000000000365200) * radix256 +
        0x19bad6000000000000000000000000000d648e,
    w0 :=
      -(((0x8a6 * radix256 +
            0xe62cd9362f698e2fb1a1c1a4045ed13dec70410509352dd7010c22949e67cf21) * radix256 +
          0x89b98c3afdee6854e1178c9fce872f63e1b5d448ce4280c18f3c4266d5f5aba0) : ℤ),
    w1 :=
      -(((0xdb6 * radix256 +
            0x88347e52537935e65e8e3c3c660ecad3268b415dec3d9a97fbefc8e7e5f32e23) * radix256 +
          0x627f076c64e0f70cd02bfb2e20d4f28eca5b8cd8a850aafee02916a4e51ad56d) : ℤ),
    w2 :=
      -(((0x1416 * radix256 +
            0xd624c11c1e555675a0fc6157070b43a5731bc35d7c877c66ff3ada257d25abc5) * radix256 +
          0xcb8f81c24ff2eb437923de24fb953c229fac8c1395d76cf8fa7dbde7b7a90e47) : ℤ),
    w3 :=
      -(((0x184a * radix256 +
            0x2091cb63b7a6c5d394f03d86e8c62a462d2fab7ec3134afcf2ff992ab12ecc5) * radix256 +
          0x810ed0db6ba23d3bfeaeac747b066ab4d50ec8e0917de00d23750b362cbccc6b) : ℤ),
    w4 :=
      -(((0x8a6 * radix256 +
            0xe62cd9362f698e2fb1a1c1a4045ed137aeb9fc123e080699dfca5aa16ff98b7b) * radix256 +
          0xf4403acc0ee192c1d6d65b5b3f61f5db3268419c6fd8eb4131ecc63916876a56) : ℤ),
    q :=
      (((0x50f * radix256 +
           0xa207a51c240fa7b6acec7a9861affcd772f10073a39be9ac02e70cf730735c3d) * radix256 +
         0xc4d666d274e90adc96374b86f72c46fb4b567119603a913de951a2f0b2c1f478) : ℤ),
    nUb := (0x4249761f5676343097047e2fb4af0000 : ℤ) },
  { k := 137, b := 655, Q := 673, N := 5,
    uLo :=
      (0x1000000 * radix256 +
          0x2240000000000000000000000000000006e3e0) * radix256 +
        0x1a4cef4000000000000000000000000006e50,
    uHi :=
      (0x1000000 * radix256 +
          0x2240000000000000000000000000000006e3e0) * radix256 +
        0x1a4cef4000000000000000000000000006e55,
    w0 :=
      (((0x93d * radix256 +
           0x361185305a533270138ef82b075dfdf25266715f9d8ecee5b204263c66a350fe) * radix256 +
         0xbbd8753dd0e43b16d8910de720d4d58a968d1d4d2556c6bfefc570f6f482d41a) : ℤ),
    w1 :=
      (((0xea4 * radix256 +
           0xc564940ef6aa58abebd1b3dddc74f826a03a4d53c70787e885378493e5bf8c1f) * radix256 +
         0x7e1a09963064cdce9dabca4be350129a1e38bcdd4c4736445f4fbd85aadfadff) : ℤ),
    w2 :=
      (((0x1573 * radix256 +
           0xd9b054e08e901af1fbe0d3dc3ba8365fd3a84e5ae10469ee5cee2d91c9444a4a) * radix256 +
         0x2b0f1270873c73651728b8c013155f127e22c872dfe14580b33fd96830f5f629) : ℤ),
    w3 :=
      (((0x19ef * radix256 +
           0xfcc0d8c52858556a81574e67a1c9ada47e4b7d387a0dced8944698f309e410a1) * radix256 +
         0xc34d257a7b510aac608736f66f1f85429943b441d5b60be4c006e574efb6dc43) : ℤ),
    w4 :=
      (((0x93d * radix256 +
           0x361185305a533270138ef82b075dfdeefd549ed323adbb9cce5ee5b4958a9d16) * radix256 +
         0x6ff56b8e16abea4b2a94c50844c5a43986f7797784f287b1466d5f171e9327c9) : ℤ),
    q :=
      -(((0x567 * radix256 +
            0x8f530ede9c57263bd842bbb2d516fbf50dde9dd99bdede053e215074281adec7) * radix256 +
          0x6fbc20094ba869080627386d411906fc7d1bfc2963383f08ced522fe14b9a915) : ℤ),
    nUb := (0x45c664ec5211bef3533fb08eab892c22 : ℤ) },
  { k := 138, b := 655, Q := 673, N := 5,
    uLo :=
      (0x800000 * radix256 +
          0x8a0000000000000000000000000000000dfb6) * radix256 +
        0x1ae12d80000000000000000000000000038a,
    uHi :=
      (0x800000 * radix256 +
          0x8a0000000000000000000000000000000dfb6) * radix256 +
        0x1ae12d80000000000000000000000000038f,
    w0 :=
      (((0x114 * radix256 +
           0xa90d610562a5fcfe1f02c3c4a42bfe2b4c01ec99b36e7d0ef2e7bd52be6b2263) * radix256 +
         0xf2e0012f5ce775060eabb238f5de12f2797e262882a1bc4f78173672a1beae6c) : ℤ),
    w1 :=
      (((0x1b6 * radix256 +
           0x7f0d4c5b7287bceafd9f339fb431293355486990875e4a5b3785ed8a9547ed28) * radix256 +
         0x49681353dc7d51dcacfe2cc5e747aa4e378bcd6b0b4ecc17b959f74035212c5c) : ℤ),
    w2 :=
      (((0x282 * radix256 +
           0x62adbd33bf3c07e583807edd9be610412cb3c235e46a76b10349f678f0e93791) * radix256 +
         0x4b67c016bca80b6c0136c8b53872fdac13b158449f9be75ce8e3e1f779bc1992) : ℤ),
    w3 :=
      (((0x308 * radix256 +
           0xaf0f1f5448eee030307e428fd490a77f63c1e6bc3e479d8f740ea2fd0d079b24) * radix256 +
         0xfef4fb83aaa78d61f4a60005ee68acb1f6ac9695061e921bcec31ed8f945494d) : ℤ),
    w4 :=
      (((0x114 * radix256 +
           0xa90d610562a5fcfe1f02c3c4a42bfe2b1a1d8e25a1af961eeb94baef13e776f4) * radix256 +
         0x5bee1d8f7bfad074937ec640c3b412fc5ba68825e7be3ec3c6ab60fd0842593d) : ℤ),
    q :=
      -(((0xa1 * radix256 +
            0xd5ffeb560fe1bfecde9c6fdb10052b2279f735cee61ada802646745e894ea4e8) * radix256 +
          0x3e57185ef84f79dbd4c1f1c4fe0cabb4589e9fa0dba37af2f041895294827634) : ℤ),
    nUb := (0x496b4d465741b6f2e8237665e33aa2cc : ℤ) },
  { k := 139, b := 655, Q := 673, N := 5,
    uLo :=
      (0x400000 * radix256 +
          0x22c0000000000000000000000000000001c5e) * radix256 +
        0xc00000000000000000000000000001b7794c000000000000000000000000001b,
    uHi :=
      (0x400000 * radix256 +
          0x22c0000000000000000000000000000001c5e) * radix256 +
        0xc00000000000000000000000000001b7794c0000000000000000000000000020,
    w0 :=
      -(((0x57b * radix256 +
            0x83b77549b7c3fc323edb2e9e8ebaf5216ef46cab2fe3c0c5de74a51ca793d405) * radix256 +
          0xe130a887b6ec148a57c6f33d48c9c298db3a52a18ac7586f978d8b98621d293d) : ℤ),
    w1 :=
      -(((0x8b0 * radix256 +
            0x8493cf6b3f120401c4fcddebadeaccf4473e630ccfda3f9bcd2f45177b9926f7) * radix256 +
          0x63f098d835286ed7c55a5cc94b5c992f3f3663014e2405ab3d4d9a065c8609fd) : ℤ),
    w2 :=
      -(((0xcba * radix256 +
            0xdc1b45f5072a634e73e7f95f3fed591482324ad99850ee8811fa645bb8a09bc6) * radix256 +
          0x50aac426e1edcd35ef53aa47402887c9a95ca29e55a931d1b7dd5d23952f46c4) : ℤ),
    w3 :=
      -(((0xf64 * radix256 +
            0x29d3f6ced5646fbe76eb8dbb4b3290899d3d6cd9267948a30d82d75c4799823a) * radix256 +
          0xb4d8698e3bf94d4b0beb4bd5fe50ed48793a44048e2ce19d5507f9fc5b1c3662) : ℤ),
    w4 :=
      -(((0x57b * radix256 +
            0x83b77549b7c3fc323edb2e9e8ebaf520f066edf5683eff9ddeb463e925f124ce) * radix256 +
          0x9fef584a91c00211c7dbda8d209b766e80b5bad9e9dde82590424858c20b34c7) : ℤ),
    q :=
      (((0x335 * radix256 +
           0xdc5a21874e07cf8621af4d1f2fd81667d39b6cdf404785ccb2c424b38987c7) * radix256 +
         0x8589a4c58ec0fcf9c1fdda0283749f05a3b8d5d77a85d5991a0b10a86167e662) : ℤ),
    nUb := (0x4d39aa24af87b966f1f3c60c2cdf8d19 : ℤ) },
  { k := 140, b := 655, Q := 673, N := 5,
    uLo :=
      (0x200000 * radix256 +
          0x8c0000000000000000000000000000000398) * radix256 +
        0xf000000000000000000000000000001c1028fffffffffffffffffffffffffffe,
    uHi :=
      (0x200000 * radix256 +
          0x8c0000000000000000000000000000000398) * radix256 +
        0xf000000000000000000000000000001c10290000000000000000000000000003,
    w0 :=
      (((0x401 * radix256 +
           0xabda1eaf6e9ae5841675dde8d4d3d82f9ff87a5cbdfc1b4a8f65db5af9e8c611) * radix256 +
         0xa01cf6f5fc10fdf17a7a9bf6a705eb45a0ca10c60764dd9f6fcce714419719c3) : ℤ),
    w1 :=
      (((0x659 * radix256 +
           0xa68a09e6f7408d2818e8b7c3bcc84a4d6f604fff37c2c57329be601f5096f501) * radix256 +
         0xc0633963e4d9f64931a70f00886931549863496e6db3234af1978f6353b26040) : ℤ),
    w2 :=
      (((0x94d * radix256 +
           0x88f5ccd4f6ebec85aa5cc6917407c5be75c23b4f928129de3ad3672ec5a59608) * radix256 +
         0xdbfeb9895be627aa6923b7e49d1638f8f694fe4bcf970e8a2279579db84bf87) : ℤ),
    w3 :=
      (((0xb3f * radix256 +
           0x6c6195d044dcab8230fbfd3c07e150d12f41e2b1aa0ce913b1d44a766bedd262) * radix256 +
         0xd906659926536efab9077bf4a6b7939f65c6a34a64b7d5606022da21f87546c9) : ℤ),
    w4 :=
      (((0x401 * radix256 +
           0xabda1eaf6e9ae5841675dde8d4d3d82f71baa17dea88507339c691feff86797a) * radix256 +
         0xee1d35fc6f25eeb3f8f8a93c43a40ee9a22d7b12a9d7368f82e6dcbe69d30463) : ℤ),
    q :=
      -(((0x257 * radix256 +
            0xfaafeb3788a5a7a40272d9dae7f47236ad54cacb850b694a50564d3aa6e0094f) * radix256 +
          0x65d93dcd2703b0b2a6d4b2e9b8fbe8b4562b478f3ec750838e05af03e9f0ce70) : ℤ),
    nUb := (0x558c5d936084d27f887edf878cea1000 : ℤ) },
  { k := 141, b := 655, Q := 673, N := 4,
    uLo :=
      (0x100000 * radix256 +
          0x234000000000000000000000000000000074) * radix256 +
        0xc4000000000000000000000000000001caaee3fffffffffffffffffffffffffe,
    uHi :=
      (0x100000 * radix256 +
          0x234000000000000000000000000000000074) * radix256 +
        0xc4000000000000000000000000000001caaee400000000000000000000000003,
    w0 :=
      (((0x88 * radix256 +
           0xc5d1ccd99da4edfa43cf7d78c63a248ff0986a11ba6b7876675bb61bcf00d2c4) * radix256 +
         0xf463176d3f803bc2f35d8e7a20ba7bc5ec20ed231e28352d296ef049c965b009) : ℤ),
    w1 :=
      (((0xd8 * radix256 +
           0xc797497fd0b3657ae03b4288547d1cafc39a69e8b4f540ba4ccbda8e71a89a5e) * radix256 +
         0x8d2308d1c72078950d69d2f3659daa617b12feca85614ca49439fcd58556b105) : ℤ),
    w2 :=
      (((0x13d * radix256 +
           0x93923f73aea5546ead3435df8112f3194dc71a5000fcb4c00cc09f4c11dedc85) * radix256 +
         0x9d87cc4d93f4a667d92277134e16473d98e940202629dac318a79db2ce54a6e3) : ℤ),
    w3 :=
      (((0x17f * radix256 +
           0xf837f661b4c18678a7078b512af31cbc94f5be70eb89cc553087f6ddbaef1391) * radix256 +
         0xc67fa211f7d390dc1570c529f2511fdfb1b90e7c1440d17bde8a933c6faead74) : ℤ),
    w4 :=
      (((0x88 * radix256 +
           0xc5d1ccd99da4edfa43cf7d78c63a248fed8321039876045e977d9cba1e74e6d3) * radix256 +
         0x6b6d0ffce9b8643ab79a5701aac26d921b94c9d44583e0ac904891eb1475828) : ℤ),
    q :=
      -(((0x50 * radix256 +
            0x1c57ca6330e77809c6bc50f8e42f8217e8992295f7dffd47dbde407991ceaa5) * radix256 +
          0x29da3190d01ccb488dee57e4d5bc77335611d3a8c28b14082b93aaf8b40b55d) : ℤ),
    nUb := (0x59eb213c7bf2c523110f1c7920ebafd4 : ℤ) },
  { k := 142, b := 655, Q := 673, N := 4,
    uLo :=
      (0x80000 * radix256 +
          0x8e00000000000000000000000000000000e) * radix256 +
        0xcda000000000000000000000000000001d47e87ffffffffffffffffffffffffe,
    uHi :=
      (0x80000 * radix256 +
          0x8e00000000000000000000000000000000e) * radix256 +
        0xcda000000000000000000000000000001d47e880000000000000000000000003,
    w0 :=
      (((0x1 * radix256 +
           0xa9149991efccb015d89470740a802cafc96f533735ea8e88ed3c83f8674182c5) * radix256 +
         0x1ff75ad7bd6559fd300b6e0728f57c2049bfa59d8e74deb512404493cb846bb7) : ℤ),
    w1 :=
      (((0x2 * radix256 +
           0xa1bc91f36d2d1aed2f1d70c39e54dbaa86e1dda2b8c69cccc1735390152d28d0) * radix256 +
         0xb783183d8c7fbc8fa53fbf2bcf37657a5d2fddb89cbd43269db422ba82def1c5) : ℤ),
    w2 :=
      (((0x3 * radix256 +
           0xdb019bb11814e024a0003114e738072f48b11bf0d7023a268a805d911126632b) * radix256 +
         0x5fd4946d6651b4f2c41aa077e9bd7334700bef844dad3a7aa88a42e3165989c4) : ℤ),
    w3 :=
      (((0x4 * radix256 +
           0xa95a0bf4ba2a9979d79d307233ed1cfcf2eb368aaf1c58e6b12d649cc5fda2ce) * radix256 +
         0x14fbb2edc06dd99de9818f76cc45e22919c216a549282efbaffa802957840e3a) : ℤ),
    w4 :=
      (((0x1 * radix256 +
           0xa9149991efccb015d89470740a802cafc96a88b154bd5f05f1a6771897db7dae) * radix256 +
         0x42db4f975c32766be1ae7b16aeb6f7cafcae53cdaaa1826dcb6b777a361adacf) : ℤ),
    q :=
      -((0xf8a7f8617d606ad75689004f93d4aefac00fb2cb5c82fa0f16692b07d4946cda * radix256 +
          0x392f5cd74fbccb37bab3ae0e3007b5d4c2563b3e77c5e03607e22389504ef52c) : ℤ),
    nUb := (0x5e7a8718e01768ac18283fea7856a0a0 : ℤ) },
  { k := 143, b := 655, Q := 673, N := 4,
    uLo :=
      (0x40000 * radix256 +
          0x23c00000000000000000000000000000001) * radix256 +
        0xe064000000000000000000000000000001de71bbfffffffffffffffffffffffe,
    uHi :=
      (0x40000 * radix256 +
          0x23c00000000000000000000000000000001) * radix256 +
        0xe064000000000000000000000000000001de71bc000000000000000000000003,
    w0 :=
      (((0x134 * radix256 +
           0xce896e81941e86f106cd167c3ef7a489d4ebdb9695d498e4be237652a9332ca3) * radix256 +
         0x22bc524701dc9ef92b2052619352600342aef4d085b6091d541795bcce5f1e58) : ℤ),
    w1 :=
      (((0x1e9 * radix256 +
           0x7279f5d19b9f25f8d4a653bf58a23811192897a36248b57664c99a25b23f89c6) * radix256 +
         0x27189079c5e9de70bdc4f490779ccad8224c025ebb4f41c39707748ae1b5823d) : ℤ),
    w2 :=
      (((0x2cd * radix256 +
           0x6f33b3ef1097753a9063f94a407802d3a2e5c778461c0c710f26a37a00b3d7d) * radix256 +
         0x612fd1482a9d1f70b8ff7d584776c959a7e55f9c4a5b004ce8c6d08b53115176) : ℤ),
    w3 :=
      (((0x362 * radix256 +
           0xee24a3397be94fdaf6f1db7a5cd6d4a7b59c34418c84f0cf57501e7862a1ff89) * radix256 +
         0xed02cdff374dfdb20e83f5ba33d182fe289804f822baf9c22a27db76a2faa0a3) : ℤ),
    w4 :=
      (((0x134 * radix256 +
           0xce896e81941e86f106cd167c3ef7a489d32e57fffd77e0b657842c0ef3060e1e) * radix256 +
         0xb774108dfefc5fe40c33116d49ee9375a1db5af588b9b0e906ed19de25071df7) : ℤ),
    q :=
      -(((0xb4 * radix256 +
            0xa3f0875007809f07cdd93d4319aa93883909b4cc84bbfb660a2cf25d232c773b) * radix256 +
          0x4d0101bf7a4cffe9abdc816f5af8834c5a89a671ea79f22b8dd807cb38226d2b) : ℤ),
    nUb := (0x633c4ef255fcb666bd2b7a101f327f2c : ℤ) },
  { k := 144, b := 655, Q := 673, N := 4,
    uLo :=
      (0x20000 * radix256 +
          0x9000000000000000000000000000000000) * radix256 +
        0x3ce40000000000000000000000000000001e888bfffffffffffffffffffffffe,
    uHi :=
      (0x20000 * radix256 +
          0x9000000000000000000000000000000000) * radix256 +
        0x3ce40000000000000000000000000000001e888c000000000000000000000003,
    w0 :=
      -(((0x4e2 * radix256 +
            0xa07aa35942b701269f2abc8e1f477bf9899263f0ddd8aaa46f4d7e32d2fb1eef) * radix256 +
          0x2de8c7879b697f8707cd2e8b80fbce60acfdbcf895cba4d02433905d32c616ab) : ℤ),
    w1 :=
      -(((0x7be * radix256 +
            0x325a7ff734c3f0d6ab5b8f787c4b0e7034bfd333d8bf8a8b574b5651f6c49dcd) * radix256 +
          0x9ed96247e8e26d430d8061aa917a65133a985326365de3865f3388a827b2b6a2) : ℤ),
    w2 :=
      -(((0xb57 * radix256 +
            0xdd9c76f97f4f1eb76a14f8050aeb1d73b2456fa7ea8da94e57a7e33d2ee65362) * radix256 +
          0x9a5a99835a6dfe33045a165a02e4e50c1585ab4db7d34b1e5d6b0baa1e5903cb) : ℤ),
    w3 :=
      -(((0xdb6 * radix256 +
            0xf418c2dd16e7fcaacc45fc40290387f65c6e7db8b681785c36f01326553c0457) * radix256 +
          0x9d2cd2f14843f5fd8e6d6e690605f9819b959949747720b8aa90a4ff2dba48c9) : ℤ),
    w4 :=
      -(((0x4e2 * radix256 +
            0xa07aa35942b701269f2abc8e1f477bf9860c40f921f62b8053ed5c6114552a5b) * radix256 +
          0x199a711f8f8b8a6cddedcc60d83473c92b48b9e1a55223b8247b62d89068acb7) : ℤ),
    q :=
      (((0x2db * radix256 +
           0x91dfdc9df20cefb00c30d2ea5d0392789e681e5a9e933b8cb8db39dba44a8225) * radix256 +
         0xade799f893d3425bb5878d14de8733f73e4b6e9c888cca18e24dc4ba5107a174) : ℤ),
    nUb := (0x6832455d9297708310d9107e2c000000 : ℤ) },
  { k := 145, b := 655, Q := 673, N := 4,
    uLo :=
      (0x10000 * radix256 +
          0x2440000000000000000000000000000000) * radix256 +
        0x7b7a0000000000000000000000000000001f2c3d3fffffffffffffffffffffe,
    uHi :=
      (0x10000 * radix256 +
          0x2440000000000000000000000000000000) * radix256 +
        0x7b7a0000000000000000000000000000001f2c3d40000000000000000000003,
    w0 :=
      -(((0x4d8 * radix256 +
            0x7fb5b168e26f01ad3d3034eef52399cc6adf10b786e80c24af6052623b6daf37) * radix256 +
          0x5ac4f93832fd2e264ebdc36ed1d2809f8d0b099ba2301b92b93428978b3afab7) : ℤ),
    w1 :=
      -(((0x7ae * radix256 +
            0x24e94fe1351fafedd02c33ec59385294cc586c9e028ea3f11d739a4110d3f304) * radix256 +
          0x4137c6faa95f7a5f7b4c573d6a849a69ccc3ab3351717a7e73abdfca474f2c6b) : ℤ),
    w2 :=
      -(((0xb40 * radix256 +
            0x5963242754800f85d69764ab87b5ebede67098473a3ce2e0f3fabb90432ded3d) * radix256 +
          0xfd4ab687302b71467778f8437cc4f680a80fb02a01697818e1448dd4fafc08d8) : ℤ),
    w3 :=
      -(((0xd9a * radix256 +
            0x8545e4aa2e2a767b24831ee3c2da382b6f19d4195e3d16048c634710bcf50f33) * radix256 +
          0x3560e601bdf049a3199b6da5db42998fa85bbabbc01710906db3d8f849ad3283) : ℤ),
    w4 :=
      -(((0x4d8 * radix256 +
            0x7fb5b168e26f01ad3d3034eef52399cc691fa6607ce5a7ffaba4d37b70b171a8) * radix256 +
          0xa6f43c16d8d4747a7711cdcf2cb59559045ebe2051aecada8a700e224c0687aa) : ℤ),
    q :=
      (((0x2d5 * radix256 +
           0xa5339e7852b0ae4092fbfefd6414b8c95ad09f12ba5111c28290ab27d0f891fe) * radix256 +
         0x71839a0a4ecd8097e08434832cfda224a7f31fab691b70aedf4d0e14a171e20b) : ℤ),
    nUb := (0x6d5e43ffe376fee95f970ecb9e635dbd : ℤ) },
  { k := 146, b := 655, Q := 673, N := 4,
    uLo :=
      (0x8000 * radix256 +
          0x920000000000000000000000000000000) * radix256 +
        0xfa5e0000000000000000000000000000001fd2337ffffffffffffffffffffe,
    uHi :=
      (0x8000 * radix256 +
          0x920000000000000000000000000000000) * radix256 +
        0xfa5e0000000000000000000000000000001fd2338000000000000000000003,
    w0 :=
      (((0x760 * radix256 +
           0xe25e71bc16a29bcaeb956d5b4cf0de751977b651e3e4d0bea5d98c74c85f6403) * radix256 +
         0x2f3bb5c4b047e5a5cf11ff4f9d987da52f7b13feca47619e6e11b2f9062d3e2b) : ℤ),
    w1 :=
      (((0xbb1 * radix256 +
           0xcf8ab396084d2d3a30246ba74f2c7f8207e84f112d385ebb7d89281cc112d108) * radix256 +
         0xc3be52b04944b4b6ca017643bb42f31ba7e333112c739e38211946ebb62f6357) : ℤ),
    w2 :=
      (((0x1121 * radix256 +
           0xda797fe47ed8af9b9f6c79236f7929193d6f15b5979ea8ed44bd0acd8b840eb3) * radix256 +
         0x7b18cb29826fbd1e38e30e6c465254edf6007629a55a9a82af310fd5643c7ded) : ℤ),
    w3 :=
      (((0x14b6 * radix256 +
           0xc4bcd87c689c763a4b4b66e804584ca8fde6c9ab2f847d4bae7f062b7d6a6da0) * radix256 +
         0x16b39193a473ef6fab6ce836074a84baaa21a313e0d745d378fbf64958daa8d0) : ℤ),
    w4 :=
      (((0x760 * radix256 +
           0xe25e71bc16a29bcaeb956d5b4cf0de75182313a23571411e6690902d4545ddc3) * radix256 +
         0xe775b402eec8d33c82314b2cd3bffe30275bc66dbc6b003c7e2fcb4d778797dc) : ℤ),
    q :=
      -(((0x450 * radix256 +
            0xed2c41d9f1aa916f448efe4c023ba10dad9a9001858328405ba52fc9e0b11933) * radix256 +
          0x86a891f669f1900bef601ddbc97e486c25bb3e072504f0162509222fb4a8dc22) : ℤ),
    nUb := (0x72c231d5d6abbf461e663e98f66f1960 : ℤ) },
  { k := 147, b := 655, Q := 673, N := 4,
    uLo :=
      (0x4000 * radix256 +
          0x24c000000000000000000000000000000) * radix256 +
        0x1fb9c000000000000000000000000000000207a72bfffffffffffffffffffe,
    uHi :=
      (0x4000 * radix256 +
          0x24c000000000000000000000000000000) * radix256 +
        0x1fb9c000000000000000000000000000000207a72c00000000000000000003,
    w0 :=
      -(((0x1be * radix256 +
            0x815ccd4a8b0b3b717de1f7ace7193fc1e0def6ce8afa48e4d7330378f55391c6) * radix256 +
          0xe481e100bdebc1f323fa4d3f15b329076e15eec24d567496ca818f5fcab4b8) : ℤ),
    w1 :=
      -(((0x2c3 * radix256 +
            0xb1b694a65f6702ac5a81be87ed305d1a2c550440a07e52a7a60bb4fd13a3ef40) * radix256 +
          0x12c08d66f3fd7b6e3088dba9b7e2f2a7273f13781fbe84ce33122cdcb60ca011) : ℤ),
    w2 :=
      -(((0x40c * radix256 +
            0xc0d5256eed1a6e46dee20338c1908502bb05f67573bd7b7cac254c175796d09b) * radix256 +
          0xc9301a81450a11f900d5b7b95c069895624174b1d74ee33efaffd02f7d8f8374) : ℤ),
    w3 :=
      -(((0x4e5 * radix256 +
            0x7fb8d8770d2d3c596664769944fc8b464156f870b77356cbf69a100943354517) * radix256 +
          0x5a6ea315ef9d43e5edd863aeeabf5df8a4091f013427815a79146b75ee74ec2c) : ℤ),
    w4 :=
      -(((0x1be * radix256 +
            0x815ccd4a8b0b3b717de1f7ace7193fc1e0b6b412119614894d12850a028087be) * radix256 +
          0xeb5e6368bd0f5f6ab257a0f0ff758383a83c5fded86fe06179e00f8b97d764c8) : ℤ),
    q :=
      (((0x105 * radix256 +
           0x3059c75bd45bc73adc9fc6db06171d5862366e9eaecef57d87e02436ac3d5d7a) * radix256 +
         0xe651ae655b867808dd092d18d53c2a2bd4ed9eeaf9f3ee31f354fd1acd789dc1) : ℤ),
    nUb := (0x7860037adfa5817ffe581356032a20d5 : ℤ) },
  { k := 148, b := 655, Q := 673, N := 4,
    uLo :=
      (0x2000 * radix256 +
          0x94000000000000000000000000000000) * radix256 +
        0x405100000000000000000000000000000002124fefffffffffffffffffffe,
    uHi :=
      (0x2000 * radix256 +
          0x94000000000000000000000000000000) * radix256 +
        0x405100000000000000000000000000000002124ff00000000000000000003,
    w0 :=
      (((0x11a * radix256 +
           0x77b172966412e75bd9421b9c148e5debf7b56a5a951ac6dc16a6b673337e18b6) * radix256 +
         0xf64a0e006c974f1ad950281b5a3e3b8c58c01fea705e5de461593a5a30fe2c6a) : ℤ),
    w1 :=
      (((0x1bf * radix256 +
           0xb3526f8069536ec6c6ccfd5197914f296e570d962c62449b5ee894dfe27da060) * radix256 +
         0xd51db7ae1d6c5324e965a829d3ab23171e34cbb6ed8ec0e7ff4b17e50ca41727) : ℤ),
    w2 :=
      (((0x28f * radix256 +
           0xde8d4af1bd0d1eac7d41c46607b372d1e5b56116a536bf350d29cb0bccd1cbd5) * radix256 +
         0xcaba813230105d4f41abc0451c2b3828ba198fe610ff43bef4ad657322a867ce) : ℤ),
    w3 :=
      (((0x318 * radix256 +
           0xfc96738562038988d675429e6c7d192742c6923cdac75606f5f87ceed27c6770) * radix256 +
         0xda5fbc0ef30761ddfe328894dd59b7a5d727d7d75835c1cde766a53c2efba491) : ℤ),
    w4 :=
      (((0x11a * radix256 +
           0x77b172966412e75bd9421b9c148e5debf7a8ae3cd04418fb336f0014ac0800a3) * radix256 +
         0x72ce265785ea31d6453f27aa7e4fc4ea9d442cf7736a89a299563d172809cd6e) : ℤ),
    q :=
      -(((0xa5 * radix256 +
            0x3ba0fcea0540876aed8ae1b58302f13d7de0ad8142c46e0b3cf54e366ddc9019) * radix256 +
          0xafa9e141bd4d394ba1c86dd3384f542b9c45ef7fa40634ad0ac83d7a38eb84ce) : ℤ),
    nUb := (0x7e39bb71facbe9caaa583622e6ec7000 : ℤ) }
]

private lemma certs_119_148_ok :
    checkFiveDBatch 119 148 certs_119_148 = true := by
  decide +kernel

/-- For $119 \le k \le 148$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_119_to_148_le_620 {k n : ℕ} (hk_lo : 119 ≤ k) (hk_hi : k ≤ 148)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 119 148 certs_119_148
    certs_119_148_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
