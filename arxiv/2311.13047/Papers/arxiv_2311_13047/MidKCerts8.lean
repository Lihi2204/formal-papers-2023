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
# Certified 5D LLL Bounds ($n \le 620$) for $269 \le k \le 298$

Verifies 5-dimensional inhomogeneous LLL certificates for $269 \le k \le 298$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_269_298 : List FiveDCert := [
  { k := 269, b := 690, Q := 708, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000000000000 * radix256 +
        0x219fffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000000 * radix256 +
        0x21a000000000000000000000000000000000000000003,
    w0 :=
      (((0x2929509ff5 * radix256 +
           0xdce813541be0d651c35ce121745f2b196171493563355159d31b4efd32646410) * radix256 +
         0x869487b44007e93db3110fd3d5ff147ccb7756d160a433f790de450f91213237) : ℤ),
    w1 :=
      (((0x413d3fc10c * radix256 +
           0xd013cf8000f8bb5a37a6f02807621fca7b9bea93e348cc4f2d70105a2c27f2cb) * radix256 +
         0x20cebf937fd407db1969ca05b50f3f8d708a0b7fdc276d93d143159acb6d18b3) : ℤ),
    w2 :=
      (((0x5f92e33a20 * radix256 +
           0xf6e9c076eaab7f021d69dfe50d7ddc6c75b6578be163f708178f0a7f3624c5cd) * radix256 +
         0xca16c07bba1a4840360f7ef76a3f348f329ddbf8a3cabce0a0cdc5b05b84a6d3) : ℤ),
    w3 :=
      (((0x738dfba38c * radix256 +
           0xe9dccb6a935102b86fb0d9e67bedd7493f926a4d7a3e222394e478e69acf663f) * radix256 +
         0xdb7f387464457609e651e5f7ba7b7562632637484925d0f889aa3ed39d7f30ec) : ℤ),
    w4 :=
      (((0x2929509ff5 * radix256 +
           0xdce813541be0d651c35ce121745f2b196171493563355159d31b4efd3176db89) * radix256 +
         0x591cfb8ad87da6376f448958bf41b35e37449cc20ea7baa4de2e00ee161bae4b) : ℤ),
    q :=
      -(((0x1813ef2116 * radix256 +
            0xf32bbc2be517e508744a0f069302f4b11a2aa15e80137af55a54c15df131c634) * radix256 +
          0xa16c3855c5274524060f7a698f00004059e9d9f937d6efc10d56736b6219200c) : ℤ),
    nUb := (0x2d7a41e662c4d065da065b6f1a38cb1ed3 : ℤ) },
  { k := 270, b := 690, Q := 708, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000000000 * radix256 +
        0x86fffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000 * radix256 +
        0x87000000000000000000000000000000000000000003,
    w0 :=
      -(((0x2c9c74963e * radix256 +
            0x6c5fd54dd463cb48c99e044c4fe558698a30b8cee2c6f269c162c7ed0e44bd56) * radix256 +
          0x781b5d439a27a58f0158d64dfdf2f208e0a7dd036d7aa86299cb13fffc46c7e6) : ℤ),
    w1 :=
      -(((0x46b4fe5b20 * radix256 +
            0x456a53502d172d6d458d908270e83ecba88d61796bc4794fe253282db686d8) * radix256 +
          0x140d167cb172a2a75a579d554a52ef45bb1c659d262f5bd4fc3b038a3d44b1d) : ℤ),
    w2 :=
      -(((0x679579ee2a * radix256 +
            0xcb7fd54297eb91cb534e830ed86e27ca553814af9ef5f6fa39716ade22f38fdd) * radix256 +
          0x50ba8f3b6a54b6b8c7aa5e0d091cda706f17f592e35f3ea9236856889e5c3e55) : ℤ),
    w3 :=
      -(((0x7d3d459000 * radix256 +
            0xdff2df6a4d2bb4f6c3487aa160f4337f6096c9318259f69811fdc9e3a409a09c) * radix256 +
          0xbbd1bafd45e357fb6788d983c47ba80c6191fdc42cfc549f468056f66eab21f6) : ℤ),
    w4 :=
      -(((0x2c9c74963e * radix256 +
            0x6c5fd54dd463cb48c99e044c4fe558698a30b8cee2c6f269c162c7ed0dc404de) * radix256 +
          0x7568e916cb00a49bfe24472106b34efee806a8b5cd2ffbc82e6b4902bfe77e0d) : ℤ),
    q :=
      (((0x1a1889c4e1 * radix256 +
           0x93e595057bc94be4a3a78944328b8fd54177d49296a4d20f8e7f8b3ba607fefc) * radix256 +
         0x5b10ec5373622d5c78ebac35dae65fadc641992afda6c57a4fcbd9aa1d141a2a) : ℤ),
    nUb := (0x2eac9d92e93bfeb7a7472e7dfb1579ef04 : ℤ) },
  { k := 271, b := 695, Q := 713, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000000000 * radix256 +
        0x43bfffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000000 * radix256 +
        0x43c000000000000000000000000000000000000000003,
    w0 :=
      -(((0x783b69f943b * radix256 +
            0x6629f28bca313cbf2dbfacc640d038e203c5ff5523d75a76bc7b9e637681c0e3) * radix256 +
          0x28727858d39605fc36fe7bae513dc17aac025c94e8bf15836017b1872d761b0) : ℤ),
    w1 :=
      -(((0xbe903788175 * radix256 +
            0x73e74a52721fcd0373e8c484df61a827faea6c0de4f8d4e6551881e7825458e7) * radix256 +
          0x9383f37195f8ef6722e3ec5db3789917533492ede4b0d40114cdc8ccac36e671) : ℤ),
    w2 :=
      -(((0x1172b96053a0 * radix256 +
            0x64f9fa3a56ed88af0528846f8ab118f93dd4960eedcee23417417c9b360405fa) * radix256 +
          0x849b89b62c969f8e540ac512f5138d2a1ccbd75759d7d69b7cd3a75942252227) : ℤ),
    w3 :=
      -(((0x15188bd4150b * radix256 +
            0x16ee87c57287bb9547fde797d9cb59ad4d0f458f7e617c6a049201158f270e8e) * radix256 +
          0x8c54ebf7900a66f724ccd4ab1d8e403331f564f3f6c507c9ac3431275b5258e7) : ℤ),
    w4 :=
      -(((0x783b69f943b * radix256 +
            0x6629f28bca313cbf2dbfacc640d038e203c5ff5523d75a76bc7b9e636baa6bf5) * radix256 +
          0xedbac545357d66b2cb9b48b3f87b33dc194366129a5108075f90d169c14e8acb) : ℤ),
    q :=
      (((0x4654cd8ed3a * radix256 +
           0xdbd57c6a7ee9044462917be9e916f45f7246cb8c1217a6f989ce38f6c79b8d4) * radix256 +
         0x64d13e1d715b968e21ed9491c69aa0d902b5a03866a31429ebb3b70a91147236) : ℤ),
    nUb := (0x2fe5db9600d2b33e239c409929665a1bcd : ℤ) },
  { k := 272, b := 690, Q := 708, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000000000 * radix256 +
        0x87ffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000 * radix256 +
        0x8800000000000000000000000000000000000000003,
    w0 :=
      (((0x113ebce188 * radix256 +
           0x569944f4b12cb805fd9a76abc82582d6fd1ba9e5c1348d80df2b1e15bafa5e56) * radix256 +
         0x6f0bb12c0f0e28f9d5b93937eecd5fcb4f94d019426f131e6422a787473c68b5) : ℤ),
    w1 :=
      (((0x1b5531a2bc * radix256 +
           0xf52e430d3c066f62ba4414534f6734a53812f39bc148ee830da5d1942647a8eb) * radix256 +
         0xdc15a618102a240840604743ad86ca5bcc38e75451a28bdfe3e098d5960be217) : ℤ),
    w2 :=
      (((0x280ab42a18 * radix256 +
           0xe8ebac4c79a6078f22bf2305c200dcc0fc9625f0d31aa5ade5d8a760c52f90ab) * radix256 +
         0xee338dbc25c0aede1e95a7f2af54bd4a0bbd2ed928cad415fbf0f6b52c2a084a) : ℤ),
    w3 :=
      (((0x3069bc6674 * radix256 +
           0x68ee9d8c533c543d670ca34dbc90385a74b69c18102a85c0d584460c3cd026c1) * radix256 +
         0xea52603c9863aae106c27ced6a5b4699af7a2acc238217404113785ff0bf304f) : ℤ),
    w4 :=
      (((0x113ebce188 * radix256 +
           0x569944f4b12cb805fd9a76abc82582d6fd1ba9e5c1348d80df2b1e15baededc7) * radix256 +
         0x74526011d6f4e32be215f0529840e049a073c7878e3b4a74131ae1767d8ca64) : ℤ),
    q :=
      -(((0xa1674c134 * radix256 +
            0x9e94fe188ad9b75cbca99da78741b1ce3af749b6001461022e7ab37e7867dc4f) * radix256 +
          0xbdd9387ddb71c5719a473c31904a8ee1bb714444b257faeb4e3f5cd14a18196a) : ℤ),
    nUb := (0x31261cd07d75f3c44faa311286cb800000 : ℤ) },
  { k := 273, b := 690, Q := 708, N := 2,
    uLo :=
      0x800000000000000000000000000000000000000000000 * radix256 +
        0x221fffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000000 * radix256 +
        0x2220000000000000000000000000000000000000003,
    w0 :=
      -(((0x2b424eddb3 * radix256 +
            0x9af1552ddc2f723ea1f8f02798a944bcbdd7e71fb8b143754c18318647e37418) * radix256 +
          0xb73bb60d69d1c96741862072fcddf87ba5480f726be4b5973d7c5b7cd2069fcd) : ℤ),
    w1 :=
      -(((0x44905cee6b * radix256 +
            0xbf2b47b8b06290b84dccc6fd65d0113de4d9edfdc93f5593a0bb35f49d76d10a) * radix256 +
          0xe4d048a6fd83043f4e5e1ac258998b7f5b5ec6fc7e8f9ef50bc2ca20de645a49) : ℤ),
    w2 :=
      -(((0x6471bf3e05 * radix256 +
            0x59a04f0968457ce879c09e760ffa4c84d9a138b1a14de2c9b4207105703c374) * radix256 +
          0x8f545fa50084ae1b1a835ee202c1b8c1642408f41abe605483c09c6c8309458e) : ℤ),
    w3 :=
      -(((0x79718365a6 * radix256 +
            0x85ba290175c35cfd6a753116c54b717a11ecc8ee531278f1390504a8167b9e51) * radix256 +
          0x8f277fe5b85110841f572ff3c278caeb91a9f094b6cb7958aab00928b66d7d13) : ℤ),
    w4 :=
      -(((0x2b424eddb3 * radix256 +
            0x9af1552ddc2f723ea1f8f02798a944bcbdd7e71fb8b143754c18318647d3d9e2) * radix256 +
          0x5bbcdfef4c844a2c393940d6108036e57c601944a2332559ee8a84844f4a54c6) : ℤ),
    q :=
      (((0x194e0e10b8 * radix256 +
           0x2439f28ad4331e79abd3d6d5cd26cc81270206de108e121e54a3046e66126915) * radix256 +
         0x95044a708ef66a977e1f118e9986eb1c4b56fff352676a2ff0a30d639b749d11) : ℤ),
    nUb := (0x326d82a05a75fcfb9abffbe25e19e530f5 : ℤ) },
  { k := 274, b := 690, Q := 708, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000000000 * radix256 +
        0x88fffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000000 * radix256 +
        0x890000000000000000000000000000000000000003,
    w0 :=
      -(((0x8b52ebae0 * radix256 +
            0x2ce5795064994bc7258f250c29325ef782b7f52c88050518cb4494e83fae6358) * radix256 +
          0xe84f2ebaba250f48f45cf9c1799aba338583b0328a5090cb77a89091e1729908) : ℤ),
    w1 :=
      -(((0xdcd2bb510 * radix256 +
            0x767bf8c41a768e89b699a973ac35a3557b700f4a45a5932713bfe487cb9fa85f) * radix256 +
          0x54f32c0c80f5a8c63aa0963fb24ec91ff64b270a3ae39b42cc4103df9c1d3b2d) : ℤ),
    w2 :=
      -(((0x143800669f * radix256 +
            0xec7f0b2b61e51e8b347786a8ce3ce81b2b89913fff6165c49cd8091183687346) * radix256 +
          0xc36cdcbd9da09305760bed574dbf9fb9ed75fb8e59e2067bdab9ab5f79d4f0d0) : ℤ),
    w3 :=
      -(((0x18721b485e * radix256 +
            0x873ef9968a924953dd179044b52da3f53f2a5856ebfe41deaaba550c871412f9) * radix256 +
          0xa99ff43b36addae554fe4e122f3b75214942112ca2a863712edb5aa9939a485d) : ℤ),
    w4 :=
      -(((0x8b52ebae0 * radix256 +
            0x2ce5795064994bc7258f250c29325ef782b7f52c88050518cb4494e83facd157) * radix256 +
          0xedae65935389750233b80d3376fb1f8bd5e6a0bac7547a366c21789e155a3bc3) : ℤ),
    q :=
      (((0x517fcfa30 * radix256 +
           0x49967f73b5dd42c2910a84678303445df8b81a1dbda08e0e487b4f9f8d9be010) * radix256 +
         0x63eec976ff45fbe7b547f9dc56bdd83477c8e0eef0c1abf73af4de5aa5db0e96) : ℤ),
    nUb := (0x33bc2ee21e82dc2c7c3426df5ce1d2513c : ℤ) },
  { k := 275, b := 695, Q := 713, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000000000 * radix256 +
        0x44bfffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000 * radix256 +
        0x44c0000000000000000000000000000000000000003,
    w0 :=
      (((0xb09c4c855d * radix256 +
           0xea833ddbc5b0472c48d0ef653ef103528398f58510b3cc4b402db97766de6fc0) * radix256 +
         0x6c6775c6113c662e1d2fd30aa6e5b8e8cf4662e87afc25469e9246c57dc33674) : ℤ),
    w1 :=
      (((0x117ebcc6041 * radix256 +
           0xea45fe4c08b44cb9d790649ea394e557211a9c3d7800e1dd9e58cee208757c29) * radix256 +
         0x1fb5ecf9bffb3e289accd7e0ce9008737c5f2dfd6307bb49902f1f4014686f) : ℤ),
    w2 :=
      (((0x19a13b502c6 * radix256 +
           0xbcaec6d2496ce9b39c987c8c00cd98dd1ce70751d4d42346798127a5757c6df7) * radix256 +
         0x3423adb7fd5a59ed271de3b16eb29e418128e935ef8257a087a3e8e8a31762a2) : ℤ),
    w3 :=
      (((0x1efcef84a39 * radix256 +
           0x75acdd8a262cb1f7e5765f9ad0b5dba0bece4c6809bc799033d120241236ea1e) * radix256 +
         0x37e0e9480ebc685fd942cda1bd9dac62c4609b9becbf1352a6088fe94c1bdc53) : ℤ),
    w4 :=
      (((0xb09c4c855d * radix256 +
           0xea833ddbc5b0472c48d0ef653ef103528398f58510b3cc4b402db97766ce8307) * radix256 +
         0x79002d32db4a8855555b1bbe3ccd666988b94747fe28bbeb08949d44bd46a67a) : ℤ),
    q :=
      -(((0x674f7fdae3 * radix256 +
            0xffc2c0704304058d8ebf753964a3e2049d81a6b8674d15925e2b156ab28d2ebb) * radix256 +
          0xd3ba379d082089f4e2a63530e5260aaf73d6be8a763e6f566c807226c6fdc9cc) : ℤ),
    nUb := (0x351243f242499810f99a4e09ea16e6cac7 : ℤ) },
  { k := 276, b := 690, Q := 708, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000000000 * radix256 +
        0x89ffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000000 * radix256 +
        0x8a000000000000000000000000000000000000003,
    w0 :=
      (((0x53f3927977 * radix256 +
           0x829294be5e2bdac5430a2137f99ce8a8bbab602243a09d637ff0c142f2fda48a) * radix256 +
         0x5416ee9b031863cae98eed4a78b0fd7012f4ee7944aee796e6b0f941ec4a58d7) : ℤ),
    w1 :=
      (((0x850f5601c5 * radix256 +
           0xdd51b5746851b905d574999cd0d0bfa5f153c663becd3b646bfad8d6a5519091) * radix256 +
         0x91ec94351a1aba958ac995cb7ba5b1a2b24758264c1aa332ea451208b337aeb4) : ℤ),
    w2 :=
      (((0xc2ede29d79 * radix256 +
           0xc53dd72e89e6594f4b282707b652674298aabad0c85aa8366f7b92a89cd9fe59) * radix256 +
         0x311e63abbe5e7beeb53801d0588827d4cb95d6d20a90c8726d601d6f3797e34d) : ℤ),
    w3 :=
      (((0xebae788d15 * radix256 +
           0xf92633b6ffc00c87f93ceb81d95f5bc93150c322c9b46f7e5afdbfa379a2f4ef) * radix256 +
         0x2f818da52502d5c6764678cca187cf44db0a958de4951b0ba16186905a731765) : ℤ),
    w4 :=
      (((0x53f3927977 * radix256 +
           0x829294be5e2bdac5430a2137f99ce8a8bbab602243a09d637ff0c142f2f9db9c) * radix256 +
         0xd42962a3aa505aeaf2a28c9ccedbf2a23c8994c0161add9c46e85cdd9bdc9c7) : ℤ),
    q :=
      -(((0x311bc3884e * radix256 +
            0x5abf20b60a25de40926a7864d733d6fd35a866417b2c9e00ec0a1793b65fb814) * radix256 +
          0xf58030d5b50146f7b848b8b8a0ac464aa26177baa44f1f764df2d9dbf08501a1) : ℤ),
    nUb := (0x366fe4ae99b461d850559e53648bbff600 : ℤ) },
  { k := 277, b := 690, Q := 708, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000000000 * radix256 +
        0x229fffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000 * radix256 +
        0x22a00000000000000000000000000000000000003,
    w0 :=
      (((0x2704433468 * radix256 +
           0x8dcb6ea900c5158d6ee5a289af4649cb19726aeedcad2ced88bd68f1ac929ed) * radix256 +
         0x451b88512b1330f121e706c825e10916ff12f5e97cef1868faaa7d5e02c21523) : ℤ),
    w1 :=
      (((0x3dd7058395 * radix256 +
           0xc352f1df3ea3b64d43a47adbcb60a0df8b155b1d9e60815e760a76bed90f967) * radix256 +
         0xfddb78075659ebb0aeed1294976840d167444da156328c35e170492a0f640cf9) : ℤ),
    w2 :=
      (((0x5a9807011a * radix256 +
           0xba4a010c92ce62b1360ad22cedc916c211095e41575f74260f63d262d890bd54) * radix256 +
         0xff09d92dde5436329b3ae6f87eac3fbf6f6140fd808c0c974223eb32fd2b2edf) : ℤ),
    w3 :=
      (((0x6d889912d9 * radix256 +
           0x3add8dcc1306a30b90f6a59a189833449efce36d5b14083e37e287d3e0ec6821) * radix256 +
         0x7de7fd6e1f5656886b26fa5c087b068c881380685c7d38f4207757039e11c595) : ℤ),
    w4 :=
      (((0x2704433468 * radix256 +
           0x8dcb6ea900c5158d6ee5a289af4649cb19726aeedcad2ced88bd68f1ac848c5) * radix256 +
         0x33e6e20d5a2164258bda277033809fb4eff67794b970fd233ce3b4746c25c4b9) : ℤ),
    q :=
      -(((0x16d2c24f2d * radix256 +
            0x358783363ddea0bfd4bed8521c1a571471a2f02ec1b35470ed4d0dcd3b96277) * radix256 +
          0xd93cfdce595fca833580577dd3a2f39a9ec38d54433b614b2eb8066af9ad964c) : ℤ),
    nUb := (0x37d53477bfd04752f90cce49d3f341336b : ℤ) },
  { k := 278, b := 690, Q := 708, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000000 * radix256 +
        0x8afffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000 * radix256 +
        0x8b00000000000000000000000000000000000003,
    w0 :=
      -(((0x85aaefad3 * radix256 +
            0x8cb56699e38562f8c3a33c47b530f7867bcbbc73b12e439ef498983130911c64) * radix256 +
          0x4fa75b7e26d55b1e5985a72c306fd56cc9f70ab1aefff5cb5536e963d1566d24) : ℤ),
    w1 :=
      -(((0xd3dbbb126 * radix256 +
            0xfa9da3fe12f6cfcebf823b39900ce164dda5b9346d498120d10b29a206a6373e) * radix256 +
          0xbd820ed6b595140deae0a1bebb76e4a6e93e3124adee816e1461c1f20104cdfc) : ℤ),
    w2 :=
      -(((0x1365de8d01 * radix256 +
            0xe3d98b79f5d17e7dcbbe0060edc086c966112805dba55c862bd55cef7b06d9cb) * radix256 +
          0x3388fef8f4ec5f1947367a0db3efa33d66f356c4c1ea87549e52c4624449a797) : ℤ),
    w3 :=
      -(((0x17740b2f66 * radix256 +
            0x62e4681a22ebdab85a26ed33c621c1a455efadde28f5659a026eefdb952459f1) * radix256 +
          0x8a55b50c942ead4794748c15cbbf7331dae1375e160069ba4192bc13ee58655e) : ℤ),
    w4 :=
      -(((0x85aaefad3 * radix256 +
            0x8cb56699e38562f8c3a33c47b530f7867bcbbc73b12e439ef498983130910449) * radix256 +
          0x5ffc719ae04b4687888b2ade65ea6cfefef218c7723cb22868af34aaa82037b5) : ℤ),
    q :=
      (((0x4e30cb653 * radix256 +
           0x6de83d642f716cd5fbdefef1dadbe9de61d9fcc0bc1b3d81dc729170d62f0fdb) * radix256 +
         0xd7908e6a2ec53a01446ad5019f59d81f1244fbae6d3260be1d4c73f0e5b8957c) : ℤ),
    nUb := (0x39425732855adf463b84241097197e7d54 : ℤ) },
  { k := 279, b := 690, Q := 708, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000000000 * radix256 +
        0x22dffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000 * radix256 +
        0x22e0000000000000000000000000000000000003,
    w0 :=
      (((0x5de3fa3153 * radix256 +
           0x1d0b58acaf11a58aba5eb2b14891f6f0c2b3dc0c97e45350474ca2d36e402c4d) * radix256 +
         0x72c1849657d423b9c290ee48dca1526535f290e6c23d58d0ac34e230b3fe1a8b) : ℤ),
    w1 :=
      (((0x94d01f6a19 * radix256 +
           0x434c78644ea2701d2fad62431638f0d6e27b3c5d8470a268126a119ddb2dd88) * radix256 +
         0x7656514345cd7f70c469d5fa24ab820844600233c7a4467aaceadac4bf675522) : ℤ),
    w2 :=
      (((0xda01cf9ec0 * radix256 +
           0xf7b4062a7de3c63996ac58388ae1976fcd98b7d96e86c435940ebde0b128d7c) * radix256 +
         0x5015318d3ecb54745f4e2bb8b69c0d17905e6240b4655322b76189d2cf4b1d40) : ℤ),
    w3 :=
      (((0x1079584ebbd * radix256 +
           0x7584505117fe76729b37379fc2b072bb60173e0a94963590c6f58e0ff09df79c) * radix256 +
         0x5e6c2fe555f5c09bf80263e0825e40bc14465e2f266846448b4782d6a60fa306) : ℤ),
    w4 :=
      (((0x5de3fa3153 * radix256 +
           0x1d0b58acaf11a58aba5eb2b14891f6f0c2b3dc0c97e45350474ca2d36e3fa4d8) * radix256 +
         0xdcece7b3e97602a846ad81995f395b9c30da1e9d26671ee4b0f9f47b246889d0) : ℤ),
    q :=
      -(((0x36ec2538c5 * radix256 +
            0xe7296ed995d88177189c2372e8d1981cab73d7b94062b6d639d9fe467005153a) * radix256 +
          0x46065962dfb3c346e5a1b2aecfbae4e2902e4a2f704186b22e6589768db7a500) : ℤ),
    nUb := (0x3ab7714961fa68e68962180e9a064af72b : ℤ) },
  { k := 280, b := 690, Q := 708, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000000 * radix256 +
        0x8bffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000 * radix256 +
        0x8c0000000000000000000000000000000000003,
    w0 :=
      -(((0x6e70c40ff * radix256 +
            0xfabc821699cc1a4598c17639fec420cb325f60bcb8ace4047329bfccf0fbcb7c) * radix256 +
          0xd829a7f2cc2f44b724d42c5c2c43b08a514c781f6a875c70daacba74397a564e) : ℤ),
    w1 :=
      -(((0xaf0b4610d * radix256 +
            0x324e8fc3e3dc5d4cab487fa665aaadaabae6c45b631008f4bf6eda92d66e92bf) * radix256 +
          0x515b8167ea3caf292cf3edb6e6efa9ff2c07cac201774effe6b8adb0dc70c768) : ℤ),
    w2 :=
      -(((0x1006f54530 * radix256 +
            0x370f1b8737104183a59073cf15cfe4e70e0c38720d6ad523c0e076c4c0a92e1d) * radix256 +
          0xed5c3b92d209f2e1fa1295878fb6cbb0c00755af5d146c12c641379a8432ba2f) : ℤ),
    w3 :=
      -(((0x1360bb03c7 * radix256 +
            0xb01bdfd8c8b122a25e92d49e384da47e1600560caabc07248bb0d65357b2fc63) * radix256 +
          0x40c935803a41d3409518f9c5610dfa1c210b9c9fb0afeb714a511b33ee680bd0) : ℤ),
    w4 :=
      -(((0x6e70c40ff * radix256 +
            0xfabc821699cc1a4598c17639fec420cb325f60bcb8ace4047329bfccf0fbc682) * radix256 +
          0x30546f7cf921ac40476a628c605600afbf21ba87a365fcfed737fee6e1d6743e) : ℤ),
    q :=
      (((0x409a8200d * radix256 +
           0x37920dad4a1043071287096c66e68cdf8887639eaa6324f04c451ac5e5782dcb) * radix256 +
         0xd820c14108771e09848850679579b631646c4b9792cd2338cba8b58ab1b74dcb) : ℤ),
    nUb := (0x3f0702218e3299d2f9964fe20a34680000 : ℤ) },
  { k := 281, b := 695, Q := 713, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000000000 * radix256 +
        0x463ffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000000 * radix256 +
        0x4640000000000000000000000000000000000003,
    w0 :=
      (((0x7e7f2c113c2 * radix256 +
           0x17567fb74239c5731ac49ca1d9200cba10ad3b65bc76c0aa997b0422c0d7a5f5) * radix256 +
         0x987745bbc1efe3dc9c191357ea566470c6b410b5ac2595325c6a428ec99fed85) : ℤ),
    w1 :=
      (((0xc87e1d0de24 * radix256 +
           0x9494f04d6828c79750a5c3d912022f8949f46d57a167876ad151abcc417da88b) * radix256 +
         0x15b77ab71a60faf5546b5ba253799ec77b26f9a0077a3af7b5f0a5a018731f29) : ℤ),
    w2 :=
      (((0x125b765ae299 * radix256 +
           0x3ce7ac746bb47bdc0c8faad737ff667238f48e81f3d20f4d0168b0bd8fa8db9b) * radix256 +
         0xf9098f34291dfdd825415ada96b89e45282ba6557e5540ab7b3c392a050a48cd) : ℤ),
    w3 :=
      (((0x1631f0ec4feb * radix256 +
           0xe88323f9e69fda97ba7f383170b80ce98703c09eb491861d5dc5cacaa70cb33a) * radix256 +
         0xfa8f2fd7156555ef3954149b5e9634a7b0c997af205682289a5de06b33de2240) : ℤ),
    w4 :=
      (((0x7e7f2c113c2 * radix256 +
           0x17567fb74239c5731ac49ca1d9200cba10ad3b65bc76c0aa997b0422c0d4cbf9) * radix256 +
         0x6d9c182f6e6e5e27f2c5719024b2b5fa7f8ac6cd3e186f849e903095adabe57b) : ℤ),
    q :=
      -(((0x49fef0fca62 * radix256 +
            0x7d3e709625ef022435e1273738e222cf394731f1e4f0c6c037d6a7a983c0a114) * radix256 +
          0x23d5c9bb94194d165f5bb86ae1fa786c2aba074226f9a99002e748e6672147a0) : ℤ),
    nUb := (0x409ebb31b7e5c23b2324053f0f2c88f890 : ℤ) },
  { k := 282, b := 695, Q := 713, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000000000 * radix256 +
        0x119ffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000 * radix256 +
        0x11a0000000000000000000000000000000000003,
    w0 :=
      (((0x4fa7a93dfd * radix256 +
           0x818b2dfe6eafda90907f21aabb8883c3d3a1298f2a61147f52fc0ee48c4eedc) * radix256 +
         0xd14c9c25802eec7c02313547b68a4b0b1c5eaf337a094841d3c40d2a9091266d) : ℤ),
    w1 :=
      (((0x7e4004a711 * radix256 +
           0xacb2f001c668083959afad8bb97f2d414af6b93779c1ba34e9f2b253b83a4cb3) * radix256 +
         0x80692d983de2332e2c42792c2ee9cc5b17e4824ccafcf146f36e4d33b6029545) : ℤ),
    w2 :=
      (((0xb8f3f8874b * radix256 +
           0x617580be0913bf1004e152ceda29ba2c1be5e8bfc7f5d481257c2d816baf1c7b) * radix256 +
         0x8d69b13d7a5626c82fe8f0f68dc4fe33ab382606601a1a5410815c1179bc1603) : ℤ),
    w3 :=
      (((0xdf9ea1526c * radix256 +
           0xe5ea0da9d4db392fcd2d9dafbd29332017bb29992193f087c8b9d33a122db374) * radix256 +
         0x539f146c8a6b0d2e02a366fa58884dc802268797ae4696a708a4dde318eb0dfa) : ℤ),
    w4 :=
      (((0x4fa7a93dfd * radix256 +
           0x818b2dfe6eafda90907f21aabb8883c3d3a1298f2a61147f52fc0ee48c4e07f) * radix256 +
         0x72f3bf42c3e4905403f74086368dcd7053c208d522a0728c6b41aa99c816cd95) : ℤ),
    q :=
      -(((0x2e985b6914 * radix256 +
            0xa49a3d21df7d0a9050a7bb710dc6a5050dbca69e871ba8ecf4c2f1656f850f2c) * radix256 +
          0x16308a7a70449e62e4b6fb47f48a0e1279523d7ece7a75884b6fed897dc47d7c) : ℤ),
    nUb := (0x423f40e752326b46201623853b642d1460 : ℤ) },
  { k := 283, b := 695, Q := 713, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000000 * radix256 +
        0x46bfffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000 * radix256 +
        0x46c000000000000000000000000000000000003,
    w0 :=
      -(((0x2d48532930a * radix256 +
            0xe64bd5f66107fa2c336c8b2e86f0a57dc2a776503da3b3db89b78485b7919e94) * radix256 +
          0x71f34c39207088d8cd0170a4cb26f91c5d42c1bd82c27cc53313b9acccb47f5) : ℤ),
    w1 :=
      -(((0x47c56672230 * radix256 +
            0xf744fa42e5962aed6de783e832617767a54108ecfd82d14a657b8b0e08e16ce) * radix256 +
          0x725b529d35e0938e092e247333b8ca6803f2df77e077d7ec373d72ed67954e01) : ℤ),
    w2 :=
      -(((0x69248b74997 * radix256 +
            0xe435f40fa4f71d6d9c8a5f9957918509f5f4b0e0463bdd0923c43a62a360c463) * radix256 +
          0x15ec14b88161b251384bd1608294cba6e9f62f2c751383df734674ac0192f587) : ℤ),
    w3 :=
      -(((0x7f1fc52d029 * radix256 +
            0xe52b2c135b99c27dc556bda518bcf65a2c3e7ba59fb5e872ea07b31ac3c8ad8c) * radix256 +
          0xadf3b25bf70f5bbe2a77d77c58cb7037fb1c71ee662cc8028c3a6a64d62a2e06) : ℤ),
    w4 :=
      -(((0x2d48532930a * radix256 +
            0xe64bd5f66107fa2c336c8b2e86f0a57dc2a776503da3b3db89b78485b7915d3f) * radix256 +
          0xd69794002608763a49d8ad8de34efdcf44c1dfeb562d5b11350f193150667070) : ℤ),
    q :=
      (((0x1a7d1348f25 * radix256 +
           0x292879adcd516882a371ed0ffc3571f8b7ac9a3e923479391ca0342b294417dc) * radix256 +
         0xf543b41a0a48a2493cf3b3cf1cb7be151583908a8da57a9aed789c4e5158f9df) : ℤ),
    nUb := (0x43e8bba0bbe1d8ffe70155ad6ae82c3422 : ℤ) },
  { k := 284, b := 695, Q := 713, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000000000 * radix256 +
        0x11bfffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000 * radix256 +
        0x11c000000000000000000000000000000000003,
    w0 :=
      (((0x49534778b65 * radix256 +
           0xab42d99d8a7893706aab01dc806679b7b674920d7f3fc256322004047680574e) * radix256 +
         0x96f2779b2472168920fb2cbbed702635194b4d64337eba13123351e036710101) : ℤ),
    w1 :=
      (((0x7437c60aa3f * radix256 +
           0x58902d40a8659a6d7cdb9849a85977e1e23237220c77a908232d972d4b58f628) * radix256 +
         0x3753ffd44c7daa1d021e4bce4ee24792d83add0bd3eb372359581371124abdae) : ℤ),
    w2 :=
      (((0xaa418f7e1ec * radix256 +
           0xf19a7d1c9ecaa69a20c8ddd9a656e2eb3aec9853a11bed0b46cba8fc2b31b34) * radix256 +
         0xa381f8ea0a5840a3695e25fbc0ec1b48e18cc833a5911b8b26a808df724d99dd) : ℤ),
    w3 :=
      (((0xcdd9a49ca53 * radix256 +
           0x82f3cf418700d13752afae7c85c186ddbf6ad318e4d64c9276a5ecb40d9a6069) * radix256 +
         0xdbd3b5419ca4fe40c0975f56feae968f857f2424add9c5838451bce1cb944266) : ℤ),
    w4 :=
      (((0x49534778b65 * radix256 +
           0xab42d99d8a7893706aab01dc806679b7b674920d7f3fc2563220040476802269) * radix256 +
         0xf9543430cd3ae6d5c2f34e833c3affe4223b60cffaf07dd8a659b776807f5df0) : ℤ),
    q :=
      -(((0x2ae47e91ed9 * radix256 +
            0xad4d53a31ded06fd1230966d27f2fe2a2bbda5148d37e6b1f10d9328d512d10d) * radix256 +
          0xb6d85f8f1dc3b9edabcb4a1d5aec9f1d941f86bc84eb6c02463afbe00b617c62) : ℤ),
    nUb := (0x459b544ff50cf40c6b6acaf69d40f21000 : ℤ) },
  { k := 285, b := 695, Q := 713, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000000 * radix256 +
        0x473ffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000 * radix256 +
        0x47400000000000000000000000000000000003,
    w0 :=
      -(((0xc1d8f7df81 * radix256 +
            0xc81dbd4b23daf6b15e6622b8a6da046e01fbb1c05a9ec7240fb18745887cd422) * radix256 +
          0x8fc80b23f40e2fe16565bfc3b6b1e6d1f607f7cf993730ac5719d45720ea1ce5) : ℤ),
    w1 :=
      -(((0x1333db6ba71 * radix256 +
            0x20fe2ea12a6daea74e5673a572816452aadeb9b997d7f47d266ea04bd54470a4) * radix256 +
          0x7713cf99dd364c0c13776e2c1ab8f056d438ff3ff558709c72cd09ef8a8eb7b3) : ℤ),
    w2 :=
      -(((0x1c2199ba5b6 * radix256 +
            0x33020f22b7928ad1f8d841138d2975ca8999a80021a151f57182eb189e49914d) * radix256 +
          0x8d8cf610865f602086825a55fb279e74815e62c2d927e974e902c89605479d63) : ℤ),
    w3 :=
      -(((0x22032e61d59 * radix256 +
            0xfb6cd83514e0ff967f957591d4a35b1dbed4ef3783fdeffc6e5f430ea4c88b8a) * radix256 +
          0xc2279fe1cf2a322eef1b2e67c85e07b5c0cd1d3323c72a931607b02ce8ee1dc1) : ℤ),
    w4 :=
      -(((0xc1d8f7df81 * radix256 +
            0xc81dbd4b23daf6b15e6622b8a6da046e01fbb1c05a9ec7240fb18745887ccfc3) * radix256 +
          0xe8ffbe91716f88e5936fa94f099c776d8c65efe5069f8a3f9affae18886d8b5d) : ℤ),
    q :=
      (((0x7164bedaef * radix256 +
           0x58e071560692b7f5eff050eccba75fe4a8e307f93d392d5916bd19064ccc6faf) * radix256 +
         0x6475a63b7855d237d87524922bb208642bc46fc78e3e57ffcde81ab61ddaa0f9) : ℤ),
    nUb := (0x4757347c32974daef886b805b24337932d : ℤ) },
  { k := 286, b := 695, Q := 713, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000000000 * radix256 +
        0x11dffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000 * radix256 +
        0x11e00000000000000000000000000000000003,
    w0 :=
      (((0x91be3bab2e * radix256 +
           0x4eb7cd71a0a0d14bfa7882070dcaf3863a8ff0bfeaae3c0527e9cc1e465e988) * radix256 +
         0x4383c513039d2c334a5906805e19058a1ed2e28bdee2f2abb35ae80e858a6fcc) : ℤ),
    w1 :=
      (((0xe6ff5200e4 * radix256 +
           0xfa9ec3c5e37465d66c2a59f81a00a12d811e25c4155705c66647a4db9806db80) * radix256 +
         0xbaaa5d4f36a28282958a6869011ce8ea25523d6cd5f3f7e59d5cb7c299e01941) : ℤ),
    w2 :=
      (((0x15267adacbc * radix256 +
           0x350f313b0608d3bd80f37780e9ca3d39e742efc30f09c8315578b7889474e87e) * radix256 +
         0xb7f94e478332dacdda2663c93cefb4ab96e58bc38bd3791383c6f01ced547098) : ℤ),
    w3 :=
      (((0x199271104fc * radix256 +
           0xb836842361fa6bacd4b4a25c9aee40dfad530b04a24923fb6487c813f4a7cb33) * radix256 +
         0x9c023ba2c261262a77fffaa6c7228f228068727d001b4a39561cf126f5ce6e5b) : ℤ),
    w4 :=
      (((0x91be3bab2e * radix256 +
           0x4eb7cd71a0a0d14bfa7882070dcaf3863a8ff0bfeaae3c0527e9cc1e465e7e3) * radix256 +
         0xbcf030e16b38a553dfd8fbc05adc9e3a32dfab2c0a8e2a8f0b6a83e92fb99b11) : ℤ),
    q :=
      -(((0x55411655b6 * radix256 +
            0xf5b346eec96a58c1ac82d1d7a923f1f51d7526b816ac220613c90819b3a2c3f1) * radix256 +
          0x96032330ba6973def867f6018e47b2ef24550c1093ad6cfaab60c7bd80bc0cab) : ℤ),
    nUb := (0x491c86437486b1b69177f751d8fdee3520 : ℤ) },
  { k := 287, b := 695, Q := 713, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000000 * radix256 +
        0x47bfffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000 * radix256 +
        0x47c0000000000000000000000000000000003,
    w0 :=
      -(((0x2f0834c7c5b * radix256 +
            0x54cc86b33f8e2337178baea6190743578ad54cc519dbc883f6a50efb23e39d95) * radix256 +
          0xd59bd5554ae80564b6f1bc12de9458f81f26335ba91e0c02d61f634298d7a25f) : ℤ),
    w1 :=
      -(((0x4a8b46791e1 * radix256 +
            0x9a88bc4166104e03354865ebf5a71de15b2b342546ad4967ef77c67fea19826) * radix256 +
          0x12800a75e02b692ce6d5d7d3bf8ed0f21214501518cd7446908b720e44f7b1e9) : ℤ),
    w2 :=
      -(((0x6d347e34113 * radix256 +
            0x5f14a944df149783f77dce6ee41daed38776ee8687862afae1325c0c030b293f) * radix256 +
          0x39c5b10bf608081757b7371c57fc85b886aa7b64e8f902d8fe42d75b6c50c486) : ℤ),
    w3 :=
      -(((0x840921cee41 * radix256 +
            0x54c374acafc1a50eedfc9c2c003ef98754d87557ee9433f3c6c3975fa691b6af) * radix256 +
          0xe187118ee9911c716ce8520e6aa8497c1b526b70f7f4c255754339e3d937a649) : ℤ),
    w4 :=
      -(((0x2f0834c7c5b * radix256 +
            0x54cc86b33f8e2337178baea6190743578ad54cc519dbc883f6a50efb23e39958) * radix256 +
          0x3013b1501cc59eb95b3c00eac9a8abc72cade82ddc96d89125ff3cfab24751b5) : ℤ),
    q :=
      (((0x1b8311b1585 * radix256 +
           0xb4dc0510d6d2e1a91bc8d7b8a6532e868add667d3a8f0c1288526d6cdac2b1c7) * radix256 +
         0xa39c42e3378438fed54e38fd79b663123cb1b5a6de069caee8d6a014b899c1e9) : ℤ),
    nUb := (0x4aeb745c1f39dcf94ef1948298f9ef218f : ℤ) },
  { k := 288, b := 695, Q := 713, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000000 * radix256 +
        0x11ffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000 * radix256 +
        0x1200000000000000000000000000000000003,
    w0 :=
      (((0x3dd574a16 * radix256 +
           0xc51548f2732b4d9f853842721a271a38c49e3be9ee648af1509643a1d20ab321) * radix256 +
         0x74e3d9993750f2fc3cc6db02055099c9c8f7e34bc585e22676d8d2e49027279c) : ℤ),
    w1 :=
      (((0x620117f08 * radix256 +
           0x8a15f4327f3ebb1e3f466a1b4180ddf8962eab2c258ca62bb019ba815be85841) * radix256 +
         0x9679c398577023b6899a663a80e7b6b6f312bae558b9085ce05a266bedcdca41) : ℤ),
    w2 :=
      (((0x8f92db8f6 * radix256 +
           0x5e6656e255a2ff1522bf36d8c7d803f34fb72d7d162e638aee0e1ab7c4d1f3aa) * radix256 +
         0x62c0d6bd645289b66a4d33a8fb0d83722dcdde276fb84ae09c8ce74cbc82ea2b) : ℤ),
    w3 :=
      (((0xad96e66a4 * radix256 +
           0xf9dc46a67363209c04211f5bf28166ed655fa62eb899cb1d5615d65f0fcf1b8) * radix256 +
         0x485c12b09a02fe2050d5f1b71bc523dbf05ed8bc90057e7ffdcedf581e70a379) : ℤ),
    w4 :=
      (((0x3dd574a16 * radix256 +
           0xc51548f2732b4d9f853842721a271a38c49e3be9ee648af1509643a1d20ab31e) * radix256 +
         0xab3b3bbeb194c58ad55a83c8c9c2ac33a63a35419e5f459da23f13a4bfc22996) : ℤ),
    q :=
      -(((0x242ba34f1 * radix256 +
            0xc500ab400c136d7eba0e27a92759c3bfd1906f4237281b3a5f8376df89dda83c) * radix256 +
          0x7e1364d7b11b3b9b600e356b45a1e620991962434349283ba667126793ae18ac) : ℤ),
    nUb := (0x4cc42a169780ef08b21b0e645e00000000 : ℤ) },
  { k := 289, b := 695, Q := 713, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000000 * radix256 +
        0x483ffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000 * radix256 +
        0x484000000000000000000000000000000003,
    w0 :=
      (((0x6f6bdc75 * radix256 +
           0xee848a0f3af7245f514f0024e8159aecd7d8d6fd07ddc4a5a8e603cdb01971da) * radix256 +
         0x585bc476afad2618b8dd343123efe64b66b1bcf3a53886ae156ce114d4a23ea2) : ℤ),
    w1 :=
      (((0xb0994016 * radix256 +
           0x1bcec2a67b972ebccf377083e8ab62e0a15fb1407661b23b0ea765fabd2108fc) * radix256 +
         0x7b98d2b77b41d85834c5b312ac3da1dbb14289fb88c705874cd5ec28db493e99) : ℤ),
    w2 :=
      (((0x102b65ac9 * radix256 +
           0x683159417bc5b9a191e8021e30f47ae4aaf15fdadb7f8e971ccc4a3f5e41cfb1) * radix256 +
         0x48653b3f64f4178e12ec3c1e7f6cb7b00a2377a0ee728d3aa889fc7e452d8d0c) : ℤ),
    w3 :=
      (((0x138cc9a20 * radix256 +
           0xe2eacdc6d2a270d5059aae70be6d450589299bf605085167b5b433e262e3d7f3) * radix256 +
         0x7c1a8297be30a14085049de5f730b9ad7198fabe66be5777478564c517c4aae5) : ℤ),
    w4 :=
      (((0x6f6bdc75 * radix256 +
           0xee848a0f3af7245f514f0024e8159aecd7d8d6fd07ddc4a5a8e603cdb01971da) * radix256 +
         0x302bf58c2cb7fcb2863d0bb42b835e529898dc0fbce4ed8eca9cdbd61ede2391) : ℤ),
    q :=
      -(((0x412d63a0 * radix256 +
            0x2d4a389740a00a5d7de8705f0095c7f3c986da436e83ed9565c1622d0d07974f) * radix256 +
          0x2370c230c61c635ad7408027b72b5381be6ca192b680a08e53043ff790eaa456) : ℤ),
    nUb := (0x4ea6d35ee19a2dc8e4981b186e99bf2c02 : ℤ) },
  { k := 290, b := 695, Q := 713, N := 2,
    uLo :=
      0x800000000000000000000000000000000000000000 * radix256 +
        0x121ffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000 * radix256 +
        0x122000000000000000000000000000000003,
    w0 :=
      -(((0x289b21f9ade * radix256 +
            0x3d1f341b3961fb37a0e153efb6cf33bb67e657dc6fc14b17082b6370feb3142a) * radix256 +
          0x6ff0800fecca103a0043db1582404f2d0cdf3d263aead9fff59781a3f9059d8b) : ℤ),
    w1 :=
      -(((0x405be5426f4 * radix256 +
            0xbe3c57d4c0ddac5d28fbdcba70c7c48cac8c2c70b1ee2846b1850eeb73eabddc) * radix256 +
          0x17c9478b8b63ff837a66dbed269af708d34c52a38196bec56187c1285a9a3e09) : ℤ),
    w2 :=
      -(((0x5e48c02e1a8 * radix256 +
            0xb9acc9798adb745482f9b025bb19c7a97f269da18fb278453774c483734a7fc7) * radix256 +
          0x92a83e36d49b07fb6a84eeb2b481a4c9fc979667d12182395782c610fbfb9caa) : ℤ),
    w3 :=
      -(((0x71fed3b6001 * radix256 +
            0x1dbb8a78a78e7fbb3bf746badfadae093a60c4216932f1d04451b607710b7df5) * radix256 +
          0xf4e637beae0fed078bf31a61515717837bceb139d198f10889e9974418be354f) : ℤ),
    w4 :=
      -(((0x289b21f9ade * radix256 +
            0x3d1f341b3961fb37a0e153efb6cf33bb67e657dc6fc14b17082b6370feb313b5) * radix256 +
          0x45ed36bba5c7b9c6324bc12c683d37bb2560b7484b4b20990423739a091cbe48) : ℤ),
    q :=
      (((0x17c0c348c16 * radix256 +
           0x811d23b9877bb125881a88cab9f890d144a5d494422cdd2fa959ab7a75382d59) * radix256 +
         0xdd8a2dda143a6a1541ed73c7347eaada3ceed7e0dfd1e572be0406044cecd6c8) : ℤ),
    nUb := (0x50939cbe4315b194dd94ba253582092ee0 : ℤ) },
  { k := 291, b := 695, Q := 713, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000000 * radix256 +
        0x48bfffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000 * radix256 +
        0x48c00000000000000000000000000000003,
    w0 :=
      -(((0xc56ed0918d * radix256 +
            0xdee13a46a2e7e4afb0300bf852136600b1ac489afaa532e2e348372c137842ea) * radix256 +
          0x4c12e87c85a5338c548d8f77170a398b113f36fc9124b9327446aa74778c2a71) : ℤ),
    w1 :=
      -(((0x138ec774cab * radix256 +
            0xb05404f1f8fb94806bd903fc4b8fc5e31d9981ef5bc592723ca5b7405b198952) * radix256 +
          0x3259e31a8474c9d3315f4e12c70cde01e2bd393ae77b45d89f23532d5fbe5ab1) : ℤ),
    w2 :=
      -(((0x1ca6cc81013 * radix256 +
            0xfa09527a254a540dc9b5eeeb9064797c5a5b2699aa79955fe4db283f6d1a9604) * radix256 +
          0x20d03fd92d732d0c0f992dfd1fcc13608fc5958ae9fd3155f61e1abf9ead9c46) : ℤ),
    w3 :=
      -(((0x22a439ea373 * radix256 +
            0xe4527e1e79efd5234d5dcdbae603e38352c9df8f1a36df8d16b201791a5c0ec5) * radix256 +
          0x1151ca8e79ddd3c934d5dffdd3e758d76152b75b4bc56ad3d2205ef49f576ea2) : ℤ),
    w4 :=
      -(((0xc56ed0918d * radix256 +
            0xdee13a46a2e7e4afb0300bf852136600b1ac489afaa532e2e348372c137842d8) * radix256 +
          0x7eb5048ab6b0a4a3c2c49f218c004ad1eec1397142ff0e7201c6fa0f7e5d0e71) : ℤ),
    q :=
      (((0x737da6bb1d * radix256 +
           0xd172caab5613afd0bba8f803f97c5fe26bed395461205f8f595d801447a15a7a) * radix256 +
         0xce26029d5be8bb309566146677e07e8e60e492a874cfc1a746d83a948dfbc2eb) : ℤ),
    nUb := (0x528ab35ce7a2909963b6600bc639694be4 : ℤ) },
  { k := 292, b := 695, Q := 713, N := 2,
    uLo :=
      0x200000000000000000000000000000000000000000 * radix256 +
        0x123fffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000 * radix256 +
        0x12400000000000000000000000000000003,
    w0 :=
      -(((0x1aedfaa7bb0 * radix256 +
            0xdce59a4a66eeea4a37593ff6169e746b87aea7a49050374da77e04ea96ed4765) * radix256 +
          0x326221ad1683aa073e031b970089efbb607dd67771d4bbad1991d6c54a3a8894) : ℤ),
    w1 :=
      -(((0x2aaeb2c99da * radix256 +
            0x8e01ce82ec6778a41ca8058f6f419b1728b0dbfc3ebb191a3bbb53896540ce03) * radix256 +
          0xbe8d50f5bf0bc264c7bf28777ded9e1afba106cfd699406f623383bc922f844d) : ℤ),
    w2 :=
      -(((0x3e8752e51f5 * radix256 +
            0x41f74113480500557966d3a265097c8f2c725d3afe0a7be0ac8becde7999cad1) * radix256 +
          0xb0a6b136aae69958321b4fb3ad70804374044c50b777652ce7c86898fa3e8ea0) : ℤ),
    w3 :=
      -(((0x4b99d8a1e55 * radix256 +
            0xba4fd608991b3d13f5b233e03836711cc815969a320cf6642172bebf30b267d3) * radix256 +
          0x60eca7fd4fd948fd354a6bce8d1a6bf6745a955dad2bb28e99ff241d5cb84197) : ℤ),
    w4 :=
      -(((0x1aedfaa7bb0 * radix256 +
            0xdce59a4a66eeea4a37593ff6169e746b87aea7a49050374da77e04ea96ed4751) * radix256 +
          0xc56db778b0886cc6714cee9fd0ed67f30b6714955bedced13dcb436556203e27) : ℤ),
    q :=
      (((0xfc0b821e29 * radix256 +
           0xb11c343885788e59e54ec59958a326aba1023457ae6ae1cc943d4e9ece539c99) * radix256 +
         0x7f64b092b7cfbcafd688ede75cd6a7628d3891d482653187f6526e89d1b487b9) : ℤ),
    nUb := (0x548c450388c82010e3d3070784f326f000 : ℤ) },
  { k := 293, b := 695, Q := 713, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000000 * radix256 +
        0x493ffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000 * radix256 +
        0x4940000000000000000000000000000003,
    w0 :=
      (((0x2548c338a6f * radix256 +
           0x86774be2b656cebda83d6be25b19efc643fc59d0617015ba2a91d44b57461540) * radix256 +
         0x53b08f5890be34477f4e555a6c1f380d8986fd6c50771c062befec7d2051d119) : ℤ),
    w1 :=
      (((0x3b18173ce05 * radix256 +
           0x904880bbe846726faa7dd3fe4b109dd3f4ebc14db70d8a167e010adde16431af) * radix256 +
         0x59385c4dededfc41a560784fc0d9a0274bc1835fe5b0270452429167722ae30f) : ℤ),
    w2 :=
      (((0x5692409d593 * radix256 +
           0xc516930d5bcd839ea931e63afcf0a06cee3f24acf7154e9f66b1e214fa8f5e18) * radix256 +
         0xdb47a74b3c74ccaaeb5f3277331c24e1c3a4da9ef67881ac294cc010668c41da) : ℤ),
    w3 :=
      (((0x68ab894591e * radix256 +
           0x346cf7b45494b73be2c8fb40318bb37642b46130bcf8f8864dcd2da1f7b17967) * radix256 +
         0xb8e5bf63c84e8aee87b342d4404cecbe6204d549fd156839ed5e62b351b2267d) : ℤ),
    w4 :=
      (((0x2548c338a6f * radix256 +
           0x86774be2b656cebda83d6be25b19efc643fc59d0617015ba2a91d44b57461532) * radix256 +
         0xe124ef45388de440126ed17c3c967b7d6602632bd2a37d841909ecaad3dd813e) : ℤ),
    q :=
      -(((0x15cf5404396 * radix256 +
            0x9d134d931efa3b20240681beff6ae0db0ef677d559d745c536f36928a1e2bb3) * radix256 +
          0xbebae2ec295ffb13192fdc90a2a5d66cc0c9a9d7c82a5958f0cd1bb12093bd49) : ℤ),
    nUb := (0x5698801d188de20a144ef09cda0f81d5ef : ℤ) },
  { k := 294, b := 695, Q := 713, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000000 * radix256 +
        0x125ffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000 * radix256 +
        0x1260000000000000000000000000000003,
    w0 :=
      -(((0x3916847d329 * radix256 +
            0x5c3504a5fe573a23354ca75b6b0172ac97627495387434a3a8fe7fef0878020d) * radix256 +
          0x3947f0ccc29993a5aaff23acf954964f95e217e066c3d94821e9258c0b2b991) : ℤ),
    w1 :=
      -(((0x5a7b7656a68 * radix256 +
            0xe004bf4dc1c4678b0f720f934dca6fb39f9d9a987fcf5a11857b61be18a5dfa9) * radix256 +
          0xf6f501e45ce05c4d9b5c6d117e709190ae4ffa11f4382273241bf26d54ecd4c8) : ℤ),
    w2 :=
      -(((0x848ddbde27f * radix256 +
            0xebf740611e037d9a366ee31a8e8cf67b709c5af0351c64c2984d769f5102a408) * radix256 +
          0x92ee4d6ffe3e51aaea9d1461f013ab392acf261fef3014fffc1bd96caa8f0c9b) : ℤ),
    w3 :=
      -(((0xa0442342b15 * radix256 +
            0x7cf7ac092d78295b6130e4a84f27bf740a1b4f316abbc408912fcde870304cc7) * radix256 +
          0x358561803021546439321802784bb190b91e2fadedfb732d9fc0872476edd3) : ℤ),
    w4 :=
      -(((0x3916847d329 * radix256 +
            0x5c3504a5fe573a23354ca75b6b0172ac97627495387434a3a8fe7fef08780202) * radix256 +
          0xb80b273480fa6200c485e8841bb284fab13b87603dbfc01696e531ade133bb0f) : ℤ),
    q :=
      (((0x2164f1d973f * radix256 +
           0x83cfbaa7c36d2d67da256837e2c8fd07083b2603475b256ddc7ce1cf102de957) * radix256 +
         0xad859845398203af56918bfef6e265428f08c482e4fc33ffa1072d6d3694bd54) : ℤ),
    nUb := (0x58af93b86f14b6635d01e39bd957aeafa0 : ℤ) },
  { k := 295, b := 695, Q := 713, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000 * radix256 +
        0x49bfffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000 * radix256 +
        0x49c000000000000000000000000000003,
    w0 :=
      -(((0x2ea75bff470 * radix256 +
            0x588be9be740ff45a7917767b59fecd937a0d51e8cf022a34eb881eadf39fbf40) * radix256 +
          0x75f3adfeb268c6065e39668e27a3896044c498a3c62f0f95652401b22fb8faf) : ℤ),
    w1 :=
      -(((0x49f1c6d76b5 * radix256 +
            0x19e5b0660c1391e0aadbc3f9269bd0488c5d64045d2fcc5c6767a1326bb928cf) * radix256 +
          0x800f66639035090ad50e1e40b8a1254a7dd2fdfe7db9c93d9a456e6dea63f2cd) : ℤ),
    w2 :=
      -(((0x6c539f24c0a * radix256 +
            0x24c762929be7f6e6579b95e128044023df4a58371d65d4bd095ae373175673c2) * radix256 +
          0xfbbc6c5c24d59e319d4d5c4d46ec47af2f8b7743a99144fdb026f5ffa72e4100) : ℤ),
    w3 :=
      -(((0x82f93faa907 * radix256 +
            0xd5449066b530874ae49e6a8d6dd2c899ba47e15b7dbc7958bcfadb585f524c2e) * radix256 +
          0x95a57237cf9d9e4aafb9a4455f3c7216c24fa70c05d307a923a4722db6ff661d) : ℤ),
    w4 :=
      -(((0x2ea75bff470 * radix256 +
            0x588be9be740ff45a7917767b59fecd937a0d51e8cf022a34eb881eadf39fbf3b) * radix256 +
          0xd275398a1fbfa68def14c9504af3e31b12c715176fce373a9b7b789227825c90) : ℤ),
    q :=
      (((0x1b4a6ad8244 * radix256 +
           0xc159c6a798039d8631c44d7dcc9d02b51250121b8e2da2277bdf828478196e5e) * radix256 +
         0xa18b0798d8b139f0ecebab4a65b9fb41ebcf550778b331a5dd7df642454cd48f) : ℤ),
    nUb := (0x5ad1af89fb23e5a4fb84b23bc530262601 : ℤ) },
  { k := 296, b := 695, Q := 713, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000000 * radix256 +
        0x127fffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000 * radix256 +
        0x128000000000000000000000000000003,
    w0 :=
      (((0x1b48d17cbc2 * radix256 +
           0x7aac11948da96c8473dc9e7b4d0ac92252d5306703aa72591b0e0268cf4f1d3b) * radix256 +
         0x706e54d9796f7be926125a35dcce4f8dd3544d40298501a37c57410967a9f20) : ℤ),
    w1 :=
      (((0x2b3eacd3068 * radix256 +
           0xc717e4e819c458279c6159bd02962b2b41d0eb5fe06ee1031a3b4a401a4ae44e) * radix256 +
         0x2b8ed6767ef914a052f8702eede4d568338479e65f96bce05d735bf0e0fb6898) : ℤ),
    w2 :=
      (((0x3f5a3ef160d * radix256 +
           0xd645a0f814177c27fc9673018b7c912e2784184165a1b5adbe3009f5ac22021) * radix256 +
         0xe6f1df385992db79454cd602570d687fc555efd9e7785206ea22cede0bae8a29) : ℤ),
    w3 :=
      (((0x4c98dd331a2 * radix256 +
           0x522257246f33a89d3f14dd4f4a3558dfbf50ea12b85951bff0ae6b5659f00b3e) * radix256 +
         0xafd02efaf895b7c5f8cff5733d5759a86974edf0eef55014b2b1089eff2ed14c) : ℤ),
    w4 :=
      (((0x1b48d17cbc2 * radix256 +
           0x7aac11948da96c8473dc9e7b4d0ac92252d5306703aa72591b0e0268cf4f1d39) * radix256 +
         0xcc1f319e4a5f596875267a1f69a03e898d775e126dc0c1c84be82590e5297488) : ℤ),
    q :=
      -(((0xff5db564a6 * radix256 +
            0x4c6bd3538c1aeba32884bb41b58b6208eefbbaf8dcc46ea9ff2d47d74afbc87c) * radix256 +
          0x61a865ebd0da1455483a0ae9ff50321fcfd19522c5995a150c8c49b0b29ca5d5) : ℤ),
    nUb := (0x5cff03ed75ac9c63dbc7d3f455f5d80000 : ℤ) },
  { k := 297, b := 695, Q := 713, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000 * radix256 +
        0x4a3ffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000 * radix256 +
        0x4a400000000000000000000000000003,
    w0 :=
      -(((0xc931042b34 * radix256 +
            0x28de6cf471c5c3224824102cf85b56da6d8c45947f57cf42e6f20c769a100be3) * radix256 +
          0x42e12c8cd3132279540d400f22f94a920e2e208aeab7fc36b3ae4b07b88e8c1f) : ℤ),
    w1 :=
      -(((0x13ee184f806 * radix256 +
            0x2dc01a18cd4bc13a3d181d63efd81bb0542a63798c3df4e9511c872fc828d023) * radix256 +
          0x70521dbfadd33d3fe0c19ce4006357eb95cfe516b52f17a61f85f50ca51f9cb2) : ℤ),
    w2 :=
      -(((0x1d326f1c022 * radix256 +
            0x9d801a233cf8e3ebc4511edfd4aa73359e58e88cffd480386f8e47ad3f40bc23) * radix256 +
          0x707f9c8f2495c8eb86803e049b3c47d5d326aba264a9d9dde46de4bef1c71fbe) : ℤ),
    w3 :=
      -(((0x234d0dc68ef * radix256 +
            0xd654cd254b31e731e44f3ced0dffb559ff98587f739238b73c9be69e43867561) * radix256 +
          0x9c309af27b735d8a328ce0225e7656032ada9c112fe657b583caba1329e0a434) : ℤ),
    w4 :=
      -(((0xc931042b34 * radix256 +
            0x28de6cf471c5c3224824102cf85b56da6d8c45947f57cf42e6f20c769a100be2) * radix256 +
          0xfa50aa87836419f3bb95be2f8a6c561bc6005b232af41e873b5e9479e9f92b0a) : ℤ),
    q :=
      (((0x75b080ccd2 * radix256 +
           0x4e1ad245b85fe17f4f40d36f77cc4d5e69e1de50ce625a66a2a7ab92e18c493) * radix256 +
         0xb3c699fa92e33f3760edda331fa8c57f46fba7f72fea46bde798753eb5d77a14) : ℤ),
    nUb := (0x5f37c1e798466dd71cd3deb9adbad441d4 : ℤ) },
  { k := 298, b := 695, Q := 713, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000000 * radix256 +
        0x129ffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000 * radix256 +
        0x12a00000000000000000000000000003,
    w0 :=
      (((0x1c067fa7765 * radix256 +
           0xcba40c4aa379ed31f008c69cbf758dc6ed21896a42bee90be5058e8a649d8aff) * radix256 +
         0x189ff8dbd17851086b9fb1b6e5f3c3f4d0b98eb952b2f133bc54b8c9a2f9a1e1) : ℤ),
    w1 :=
      (((0x2c6b4fb2add * radix256 +
           0x4c1f3bb2e90a55f90467dfc31b2f2b072ff6e2507ee8b51bd9ce443dc15ecd63) * radix256 +
         0x1359ed07fb87554ee2d38c67d0b23731856656a69cb1e99b4631f53eb2d6eb3c) : ℤ),
    w2 :=
      (((0x4112ab83cd7 * radix256 +
           0x3b4822363e4880724253cc3e064de71082b40f57d5619db6aede5a9f0ac113b1) * radix256 +
         0xef1626f385d4775dea98b3b88acdbb3f1631453f6e75219fb22edaff106b3149) : ℤ),
    w3 :=
      (((0x4ead5d355f0 * radix256 +
           0x57d61016b72b0459bd3753db0159c8aa1d35c53c47c39d28607843c26d6c84f1) * radix256 +
         0xf70338ca2ba7fe9b41745ce3e149f390cebf39feb7ee05e3ddaa92433db37b3d) : ℤ),
    w4 :=
      (((0x1c067fa7765 * radix256 +
           0xcba40c4aa379ed31f008c69cbf758dc6ed21896a42bee90be5058e8a649d8afe) * radix256 +
         0xc7c2beaf2e2f5798fb9d40628b016d7de919d20f8a3766fb1c520a9345259edd) : ℤ),
    q :=
      -(((0x1064d00b377 * radix256 +
            0x807b2f68459068c7145f19265bb99d4042d558e63c29cc0ff4c8b5b35cc142c1) * radix256 +
          0x5f90cf0f6aac6f502a0613c89f4c4fe63829ad59d602f123024b1bea1864c4fa) : ℤ),
    nUb := (0x617c1b27d6a7744a3994ab3fe096fc1560 : ℤ) }
]

private lemma certs_269_298_ok :
    checkFiveDBatch 269 298 certs_269_298 = true := by
  decide +kernel

/-- For $269 \le k \le 298$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_269_to_298_le_620 {k n : ℕ} (hk_lo : 269 ≤ k) (hk_hi : k ≤ 298)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 269 298 certs_269_298
    certs_269_298_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
