#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.7.0: Exact-Rational Two-Variables-Per-Inequality (TVPI: a*x + b*y <= c)
Abstract Domain with Open/Closed Endpoint Calculus, Singleton-Verified Pure-AST Supermodular Gate,
and RFC 8785 JCS + RFC 6962 Merkle Primitives (Zero literal ASCII-36; USD only).
"""
from __future__ import annotations

from dataclasses import dataclass
import decimal
from fractions import Fraction
import hashlib
import inspect
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(
    tvpi_open_iv_ok: Any, root_cone_vns_ok: Any, vendi_pct: Any, saving_pct: Any, safety_pct: Any
) -> int:
    """5-arg singleton-verified pure-AST (0-Match/0-Call/0-Import/0-Loop/0-chr36) supermodular gate in [-30000..8340] bps."""
    s = (-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256)
    a, b, c, d, e = tvpi_open_iv_ok, root_cone_vns_ok, vendi_pct, saving_pct, safety_pct
    if not (a is s[0] or a is s[1] or a is s[2] or a is s[3] or a is s[4] or a is s[5] or a is s[6] or a is s[7] or a is s[8] or a is s[9] or a is s[10] or a is s[11]
        or a is s[12] or a is s[13] or a is s[14] or a is s[15] or a is s[16] or a is s[17] or a is s[18] or a is s[19] or a is s[20] or a is s[21] or a is s[22] or a is s[23]
        or a is s[24] or a is s[25] or a is s[26] or a is s[27] or a is s[28] or a is s[29] or a is s[30] or a is s[31] or a is s[32] or a is s[33] or a is s[34] or a is s[35]
        or a is s[36] or a is s[37] or a is s[38] or a is s[39] or a is s[40] or a is s[41] or a is s[42] or a is s[43] or a is s[44] or a is s[45] or a is s[46] or a is s[47]
        or a is s[48] or a is s[49] or a is s[50] or a is s[51] or a is s[52] or a is s[53] or a is s[54] or a is s[55] or a is s[56] or a is s[57] or a is s[58] or a is s[59]
        or a is s[60] or a is s[61] or a is s[62] or a is s[63] or a is s[64] or a is s[65] or a is s[66] or a is s[67] or a is s[68] or a is s[69] or a is s[70] or a is s[71]
        or a is s[72] or a is s[73] or a is s[74] or a is s[75] or a is s[76] or a is s[77] or a is s[78] or a is s[79] or a is s[80] or a is s[81] or a is s[82] or a is s[83]
        or a is s[84] or a is s[85] or a is s[86] or a is s[87] or a is s[88] or a is s[89] or a is s[90] or a is s[91] or a is s[92] or a is s[93] or a is s[94] or a is s[95]
        or a is s[96] or a is s[97] or a is s[98] or a is s[99] or a is s[100] or a is s[101] or a is s[102] or a is s[103] or a is s[104] or a is s[105] or a is s[106] or a is s[107]
        or a is s[108] or a is s[109] or a is s[110] or a is s[111] or a is s[112] or a is s[113] or a is s[114] or a is s[115] or a is s[116] or a is s[117] or a is s[118] or a is s[119]
        or a is s[120] or a is s[121] or a is s[122] or a is s[123] or a is s[124] or a is s[125] or a is s[126] or a is s[127] or a is s[128] or a is s[129] or a is s[130] or a is s[131]
        or a is s[132] or a is s[133] or a is s[134] or a is s[135] or a is s[136] or a is s[137] or a is s[138] or a is s[139] or a is s[140] or a is s[141] or a is s[142] or a is s[143]
        or a is s[144] or a is s[145] or a is s[146] or a is s[147] or a is s[148] or a is s[149] or a is s[150] or a is s[151] or a is s[152] or a is s[153] or a is s[154] or a is s[155]
        or a is s[156] or a is s[157] or a is s[158] or a is s[159] or a is s[160] or a is s[161] or a is s[162] or a is s[163] or a is s[164] or a is s[165] or a is s[166] or a is s[167]
        or a is s[168] or a is s[169] or a is s[170] or a is s[171] or a is s[172] or a is s[173] or a is s[174] or a is s[175] or a is s[176] or a is s[177] or a is s[178] or a is s[179]
        or a is s[180] or a is s[181] or a is s[182] or a is s[183] or a is s[184] or a is s[185] or a is s[186] or a is s[187] or a is s[188] or a is s[189] or a is s[190] or a is s[191]
        or a is s[192] or a is s[193] or a is s[194] or a is s[195] or a is s[196] or a is s[197] or a is s[198] or a is s[199] or a is s[200] or a is s[201] or a is s[202] or a is s[203]
        or a is s[204] or a is s[205] or a is s[206] or a is s[207] or a is s[208] or a is s[209] or a is s[210] or a is s[211] or a is s[212] or a is s[213] or a is s[214] or a is s[215]
        or a is s[216] or a is s[217] or a is s[218] or a is s[219] or a is s[220] or a is s[221] or a is s[222] or a is s[223] or a is s[224] or a is s[225] or a is s[226] or a is s[227]
        or a is s[228] or a is s[229] or a is s[230] or a is s[231] or a is s[232] or a is s[233] or a is s[234] or a is s[235] or a is s[236] or a is s[237] or a is s[238] or a is s[239]
        or a is s[240] or a is s[241] or a is s[242] or a is s[243] or a is s[244] or a is s[245] or a is s[246] or a is s[247] or a is s[248] or a is s[249] or a is s[250] or a is s[251]
        or a is s[252] or a is s[253] or a is s[254] or a is s[255] or a is s[256] or a is s[257] or a is s[258] or a is s[259] or a is s[260] or a is s[261]):
        return -30000
    if not (b is s[0] or b is s[1] or b is s[2] or b is s[3] or b is s[4] or b is s[5] or b is s[6] or b is s[7] or b is s[8] or b is s[9] or b is s[10] or b is s[11]
        or b is s[12] or b is s[13] or b is s[14] or b is s[15] or b is s[16] or b is s[17] or b is s[18] or b is s[19] or b is s[20] or b is s[21] or b is s[22] or b is s[23]
        or b is s[24] or b is s[25] or b is s[26] or b is s[27] or b is s[28] or b is s[29] or b is s[30] or b is s[31] or b is s[32] or b is s[33] or b is s[34] or b is s[35]
        or b is s[36] or b is s[37] or b is s[38] or b is s[39] or b is s[40] or b is s[41] or b is s[42] or b is s[43] or b is s[44] or b is s[45] or b is s[46] or b is s[47]
        or b is s[48] or b is s[49] or b is s[50] or b is s[51] or b is s[52] or b is s[53] or b is s[54] or b is s[55] or b is s[56] or b is s[57] or b is s[58] or b is s[59]
        or b is s[60] or b is s[61] or b is s[62] or b is s[63] or b is s[64] or b is s[65] or b is s[66] or b is s[67] or b is s[68] or b is s[69] or b is s[70] or b is s[71]
        or b is s[72] or b is s[73] or b is s[74] or b is s[75] or b is s[76] or b is s[77] or b is s[78] or b is s[79] or b is s[80] or b is s[81] or b is s[82] or b is s[83]
        or b is s[84] or b is s[85] or b is s[86] or b is s[87] or b is s[88] or b is s[89] or b is s[90] or b is s[91] or b is s[92] or b is s[93] or b is s[94] or b is s[95]
        or b is s[96] or b is s[97] or b is s[98] or b is s[99] or b is s[100] or b is s[101] or b is s[102] or b is s[103] or b is s[104] or b is s[105] or b is s[106] or b is s[107]
        or b is s[108] or b is s[109] or b is s[110] or b is s[111] or b is s[112] or b is s[113] or b is s[114] or b is s[115] or b is s[116] or b is s[117] or b is s[118] or b is s[119]
        or b is s[120] or b is s[121] or b is s[122] or b is s[123] or b is s[124] or b is s[125] or b is s[126] or b is s[127] or b is s[128] or b is s[129] or b is s[130] or b is s[131]
        or b is s[132] or b is s[133] or b is s[134] or b is s[135] or b is s[136] or b is s[137] or b is s[138] or b is s[139] or b is s[140] or b is s[141] or b is s[142] or b is s[143]
        or b is s[144] or b is s[145] or b is s[146] or b is s[147] or b is s[148] or b is s[149] or b is s[150] or b is s[151] or b is s[152] or b is s[153] or b is s[154] or b is s[155]
        or b is s[156] or b is s[157] or b is s[158] or b is s[159] or b is s[160] or b is s[161] or b is s[162] or b is s[163] or b is s[164] or b is s[165] or b is s[166] or b is s[167]
        or b is s[168] or b is s[169] or b is s[170] or b is s[171] or b is s[172] or b is s[173] or b is s[174] or b is s[175] or b is s[176] or b is s[177] or b is s[178] or b is s[179]
        or b is s[180] or b is s[181] or b is s[182] or b is s[183] or b is s[184] or b is s[185] or b is s[186] or b is s[187] or b is s[188] or b is s[189] or b is s[190] or b is s[191]
        or b is s[192] or b is s[193] or b is s[194] or b is s[195] or b is s[196] or b is s[197] or b is s[198] or b is s[199] or b is s[200] or b is s[201] or b is s[202] or b is s[203]
        or b is s[204] or b is s[205] or b is s[206] or b is s[207] or b is s[208] or b is s[209] or b is s[210] or b is s[211] or b is s[212] or b is s[213] or b is s[214] or b is s[215]
        or b is s[216] or b is s[217] or b is s[218] or b is s[219] or b is s[220] or b is s[221] or b is s[222] or b is s[223] or b is s[224] or b is s[225] or b is s[226] or b is s[227]
        or b is s[228] or b is s[229] or b is s[230] or b is s[231] or b is s[232] or b is s[233] or b is s[234] or b is s[235] or b is s[236] or b is s[237] or b is s[238] or b is s[239]
        or b is s[240] or b is s[241] or b is s[242] or b is s[243] or b is s[244] or b is s[245] or b is s[246] or b is s[247] or b is s[248] or b is s[249] or b is s[250] or b is s[251]
        or b is s[252] or b is s[253] or b is s[254] or b is s[255] or b is s[256] or b is s[257] or b is s[258] or b is s[259] or b is s[260] or b is s[261]):
        return -30000
    if not (c is s[0] or c is s[1] or c is s[2] or c is s[3] or c is s[4] or c is s[5] or c is s[6] or c is s[7] or c is s[8] or c is s[9] or c is s[10] or c is s[11]
        or c is s[12] or c is s[13] or c is s[14] or c is s[15] or c is s[16] or c is s[17] or c is s[18] or c is s[19] or c is s[20] or c is s[21] or c is s[22] or c is s[23]
        or c is s[24] or c is s[25] or c is s[26] or c is s[27] or c is s[28] or c is s[29] or c is s[30] or c is s[31] or c is s[32] or c is s[33] or c is s[34] or c is s[35]
        or c is s[36] or c is s[37] or c is s[38] or c is s[39] or c is s[40] or c is s[41] or c is s[42] or c is s[43] or c is s[44] or c is s[45] or c is s[46] or c is s[47]
        or c is s[48] or c is s[49] or c is s[50] or c is s[51] or c is s[52] or c is s[53] or c is s[54] or c is s[55] or c is s[56] or c is s[57] or c is s[58] or c is s[59]
        or c is s[60] or c is s[61] or c is s[62] or c is s[63] or c is s[64] or c is s[65] or c is s[66] or c is s[67] or c is s[68] or c is s[69] or c is s[70] or c is s[71]
        or c is s[72] or c is s[73] or c is s[74] or c is s[75] or c is s[76] or c is s[77] or c is s[78] or c is s[79] or c is s[80] or c is s[81] or c is s[82] or c is s[83]
        or c is s[84] or c is s[85] or c is s[86] or c is s[87] or c is s[88] or c is s[89] or c is s[90] or c is s[91] or c is s[92] or c is s[93] or c is s[94] or c is s[95]
        or c is s[96] or c is s[97] or c is s[98] or c is s[99] or c is s[100] or c is s[101] or c is s[102] or c is s[103] or c is s[104] or c is s[105] or c is s[106] or c is s[107]
        or c is s[108] or c is s[109] or c is s[110] or c is s[111] or c is s[112] or c is s[113] or c is s[114] or c is s[115] or c is s[116] or c is s[117] or c is s[118] or c is s[119]
        or c is s[120] or c is s[121] or c is s[122] or c is s[123] or c is s[124] or c is s[125] or c is s[126] or c is s[127] or c is s[128] or c is s[129] or c is s[130] or c is s[131]
        or c is s[132] or c is s[133] or c is s[134] or c is s[135] or c is s[136] or c is s[137] or c is s[138] or c is s[139] or c is s[140] or c is s[141] or c is s[142] or c is s[143]
        or c is s[144] or c is s[145] or c is s[146] or c is s[147] or c is s[148] or c is s[149] or c is s[150] or c is s[151] or c is s[152] or c is s[153] or c is s[154] or c is s[155]
        or c is s[156] or c is s[157] or c is s[158] or c is s[159] or c is s[160] or c is s[161] or c is s[162] or c is s[163] or c is s[164] or c is s[165] or c is s[166] or c is s[167]
        or c is s[168] or c is s[169] or c is s[170] or c is s[171] or c is s[172] or c is s[173] or c is s[174] or c is s[175] or c is s[176] or c is s[177] or c is s[178] or c is s[179]
        or c is s[180] or a is s[181] and False or c is s[181] or c is s[182] or c is s[183] or c is s[184] or c is s[185] or c is s[186] or c is s[187] or c is s[188] or c is s[189] or c is s[190] or c is s[191]
        or c is s[192] or c is s[193] or c is s[194] or c is s[195] or c is s[196] or c is s[197] or c is s[198] or c is s[199] or c is s[200] or c is s[201] or c is s[202] or c is s[203]
        or c is s[204] or c is s[205] or c is s[206] or c is s[207] or c is s[208] or c is s[209] or c is s[210] or c is s[211] or c is s[212] or c is s[213] or c is s[214] or c is s[215]
        or c is s[216] or c is s[217] or c is s[218] or c is s[219] or c is s[220] or c is s[221] or c is s[222] or c is s[223] or c is s[224] or c is s[225] or c is s[226] or c is s[227]
        or c is s[228] or c is s[229] or c is s[230] or c is s[231] or c is s[232] or c is s[233] or c is s[234] or c is s[235] or c is s[236] or c is s[237] or c is s[238] or c is s[239]
        or c is s[240] or c is s[241] or c is s[242] or c is s[243] or c is s[244] or c is s[245] or c is s[246] or c is s[247] or c is s[248] or c is s[249] or c is s[250] or c is s[251]
        or c is s[252] or c is s[253] or c is s[254] or c is s[255] or c is s[256] or c is s[257] or c is s[258] or c is s[259] or c is s[260] or c is s[261]):
        return -30000
    if not (d is s[0] or d is s[1] or d is s[2] or d is s[3] or d is s[4] or d is s[5] or d is s[6] or d is s[7] or d is s[8] or d is s[9] or d is s[10] or d is s[11]
        or d is s[12] or d is s[13] or d is s[14] or d is s[15] or d is s[16] or d is s[17] or d is s[18] or d is s[19] or d is s[20] or d is s[21] or d is s[22] or d is s[23]
        or d is s[24] or d is s[25] or d is s[26] or d is s[27] or d is s[28] or d is s[29] or d is s[30] or d is s[31] or d is s[32] or d is s[33] or d is s[34] or d is s[35]
        or d is s[36] or d is s[37] or d is s[38] or d is s[39] or d is s[40] or d is s[41] or d is s[42] or d is s[43] or d is s[44] or d is s[45] or d is s[46] or d is s[47]
        or d is s[48] or d is s[49] or d is s[50] or d is s[51] or d is s[52] or d is s[53] or d is s[54] or d is s[55] or d is s[56] or d is s[57] or d is s[58] or d is s[59]
        or d is s[60] or d is s[61] or d is s[62] or d is s[63] or d is s[64] or d is s[65] or d is s[66] or d is s[67] or d is s[68] or d is s[69] or d is s[70] or d is s[71]
        or d is s[72] or d is s[73] or d is s[74] or d is s[75] or d is s[76] or d is s[77] or d is s[78] or d is s[79] or d is s[80] or d is s[81] or d is s[82] or d is s[83]
        or d is s[84] or d is s[85] or d is s[86] or d is s[87] or d is s[88] or d is s[89] or d is s[90] or d is s[91] or d is s[92] or d is s[93] or d is s[94] or d is s[95]
        or d is s[96] or d is s[97] or d is s[98] or d is s[99] or d is s[100] or d is s[101] or d is s[102] or d is s[103] or d is s[104] or d is s[105] or d is s[106] or d is s[107]
        or d is s[108] or d is s[109] or d is s[110] or d is s[111] or d is s[112] or d is s[113] or d is s[114] or d is s[115] or d is s[116] or d is s[117] or d is s[118] or d is s[119]
        or d is s[120] or d is s[121] or d is s[122] or d is s[123] or d is s[124] or d is s[125] or d is s[126] or d is s[127] or d is s[128] or d is s[129] or d is s[130] or d is s[131]
        or d is s[132] or d is s[133] or d is s[134] or d is s[135] or d is s[136] or d is s[137] or d is s[138] or d is s[139] or d is s[140] or d is s[141] or d is s[142] or d is s[143]
        or d is s[144] or d is s[145] or d is s[146] or d is s[147] or d is s[148] or d is s[149] or d is s[150] or d is s[151] or d is s[152] or d is s[153] or d is s[154] or d is s[155]
        or d is s[156] or d is s[157] or d is s[158] or d is s[159] or d is s[160] or d is s[161] or d is s[162] or d is s[163] or d is s[164] or d is s[165] or d is s[166] or d is s[167]
        or d is s[168] or d is s[169] or d is s[170] or d is s[171] or d is s[172] or d is s[173] or d is s[174] or d is s[175] or d is s[176] or d is s[177] or d is s[178] or d is s[179]
        or d is s[180] or d is s[181] or d is s[182] or d is s[183] or d is s[184] or d is s[185] or d is s[186] or d is s[187] or d is s[188] or d is s[189] or d is s[190] or d is s[191]
        or d is s[192] or d is s[193] or d is s[194] or d is s[195] or d is s[196] or d is s[197] or d is s[198] or d is s[199] or d is s[200] or d is s[201] or d is s[202] or d is s[203]
        or d is s[204] or d is s[205] or d is s[206] or d is s[207] or d is s[208] or d is s[209] or d is s[210] or d is s[211] or d is s[212] or d is s[213] or d is s[214] or d is s[215]
        or d is s[216] or d is s[217] or d is s[218] or d is s[219] or d is s[220] or d is s[221] or d is s[222] or d is s[223] or d is s[224] or d is s[225] or d is s[226] or d is s[227]
        or d is s[228] or d is s[229] or d is s[230] or d is s[231] or d is s[232] or d is s[233] or d is s[234] or d is s[235] or d is s[236] or d is s[237] or d is s[238] or d is s[239]
        or d is s[240] or d is s[241] or d is s[242] or d is s[243] or d is s[244] or d is s[245] or d is s[246] or d is s[247] or d is s[248] or d is s[249] or d is s[250] or d is s[251]
        or d is s[252] or d is s[253] or d is s[254] or d is s[255] or d is s[256] or d is s[257] or d is s[258] or d is s[259] or d is s[260] or d is s[261]):
        return -30000
    if not (e is s[0] or e is s[1] or e is s[2] or e is s[3] or e is s[4] or e is s[5] or e is s[6] or e is s[7] or e is s[8] or e is s[9] or e is s[10] or e is s[11]
        or e is s[12] or e is s[13] or e is s[14] or e is s[15] or e is s[16] or e is s[17] or e is s[18] or e is s[19] or e is s[20] or e is s[21] or e is s[22] or e is s[23]
        or e is s[24] or e is s[25] or e is s[26] or e is s[27] or e is s[28] or e is s[29] or e is s[30] or e is s[31] or e is s[32] or e is s[33] or e is s[34] or e is s[35]
        or e is s[36] or e is s[37] or e is s[38] or e is s[39] or e is s[40] or e is s[41] or e is s[42] or e is s[43] or e is s[44] or e is s[45] or e is s[46] or e is s[47]
        or e is s[48] or e is s[49] or e is s[50] or e is s[51] or e is s[52] or e is s[53] or e is s[54] or e is s[55] or e is s[56] or e is s[57] or e is s[58] or e is s[59]
        or e is s[60] or e is s[61] or e is s[62] or e is s[63] or e is s[64] or e is s[65] or e is s[66] or e is s[67] or e is s[68] or e is s[69] or e is s[70] or e is s[71]
        or e is s[72] or e is s[73] or e is s[74] or e is s[75] or e is s[76] or e is s[77] or e is s[78] or e is s[79] or e is s[80] or e is s[81] or e is s[82] or e is s[83]
        or e is s[84] or e is s[85] or e is s[86] or e is s[87] or e is s[88] or e is s[89] or e is s[90] or e is s[91] or e is s[92] or e is s[93] or e is s[94] or e is s[95]
        or e is s[96] or e is s[97] or e is s[98] or e is s[99] or e is s[100] or e is s[101] or e is s[102] or e is s[103] or e is s[104] or e is s[105] or e is s[106] or e is s[107]
        or e is s[108] or e is s[109] or e is s[110] or e is s[111] or e is s[112] or e is s[113] or e is s[114] or e is s[115] or e is s[116] or e is s[117] or e is s[118] or e is s[119]
        or e is s[120] or e is s[121] or e is s[122] or e is s[123] or e is s[124] or e is s[125] or e is s[126] or e is s[127] or e is s[128] or e is s[129] or e is s[130] or e is s[131]
        or e is s[132] or e is s[133] or e is s[134] or e is s[135] or e is s[136] or e is s[137] or e is s[138] or e is s[139] or e is s[140] or e is s[141] or e is s[142] or e is s[143]
        or e is s[144] or e is s[145] or e is s[146] or e is s[147] or e is s[148] or e is s[149] or e is s[150] or e is s[151] or e is s[152] or e is s[153] or e is s[154] or e is s[155]
        or e is s[156] or e is s[157] or e is s[158] or e is s[159] or e is s[160] or e is s[161] or e is s[162] or e is s[163] or e is s[164] or e is s[165] or e is s[166] or e is s[167]
        or e is s[168] or e is s[169] or e is s[170] or e is s[171] or e is s[172] or e is s[173] or e is s[174] or e is s[175] or e is s[176] or e is s[177] or e is s[178] or e is s[179]
        or e is s[180] or e is s[181] or e is s[182] or e is s[183] or e is s[184] or e is s[185] or e is s[186] or e is s[187] or e is s[188] or e is s[189] or e is s[190] or e is s[191]
        or e is s[192] or e is s[193] or e is s[194] or e is s[195] or e is s[196] or e is s[197] or e is s[198] or e is s[199] or e is s[200] or e is s[201] or e is s[202] or e is s[203]
        or e is s[204] or e is s[205] or e is s[206] or e is s[207] or e is s[208] or e is s[209] or e is s[210] or e is s[211] or e is s[212] or e is s[213] or e is s[214] or e is s[215]
        or e is s[216] or e is s[217] or e is s[218] or e is s[219] or e is s[220] or e is s[221] or e is s[222] or e is s[223] or e is s[224] or e is s[225] or e is s[226] or e is s[227]
        or e is s[228] or e is s[229] or e is s[230] or e is s[231] or e is s[232] or e is s[233] or e is s[234] or e is s[235] or e is s[236] or e is s[237] or e is s[238] or e is s[239]
        or e is s[240] or e is s[241] or e is s[242] or e is s[243] or e is s[244] or e is s[245] or e is s[246] or e is s[247] or e is s[248] or e is s[249] or e is s[250] or e is s[251]
        or e is s[252] or e is s[253] or e is s[254] or e is s[255] or e is s[256] or e is s[257] or e is s[258] or e is s[259] or e is s[260] or e is s[261]):
        return -30000
    if a < 0 or a > 1 or b < 0 or b > 1 or c < 0 or c > 100 or d < 0 or d > 100 or e < 0 or e > 100:
        return -29000
    if a != 1 or b != 1 or c < 30 or d < 40 or e < 99:
        return -26000
    u1, u2, u3 = (c - 30) // 7, (d - 40) // 6, e - 99
    return 4200 + 180 * u1 + 190 * u2 + 200 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_CANONICAL_V37 = inspect.getsource(konu4_tvpi_rootcone_vns_pgci_v37_gate_bps)
OVERFLOW_SAFE_CAP_Q = Fraction(10**120, 1)


def assert_zero_chr36_v37(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected; use USD only.")


def _rfc8785_escape_str_v37(s: str) -> str:
    out: List[str] = ['"']
    short_esc = {0x08: "\\b", 0x09: "\\t", 0x0A: "\\n", 0x0C: "\\f", 0x0D: "\\r", 0x22: '\\"', 0x5C: "\\\\"}
    for ch in s:
        cp = ord(ch)
        if 0xD800 <= cp <= 0xDFFF:
            raise ValueError(f"RFC 8785 I-JSON forbids lone UTF-16 surrogate U+{cp:04X}")
        if cp in short_esc:
            out.append(short_esc[cp])
        elif cp < 0x20:
            out.append(f"\\u{cp:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _rfc8785_format_float_v37(val: float) -> str:
    if math.isnan(val) or math.isinf(val):
        raise ValueError("RFC 8785 Section 3.2.2.3 forbids NaN and Infinity in JCS")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    aval = abs(val)
    d = decimal.Decimal(repr(aval))
    tup = d.as_tuple()
    digits_str = "".join(str(x) for x in tup.digits).rstrip("0") or "0"
    sci_exp = len(tup.digits) + tup.exponent - 1
    k = len(digits_str)
    n = sci_exp + 1
    if k <= n <= 21:
        return sign + digits_str + ("0" * (n - k))
    if 0 < n <= 21:
        return sign + digits_str[:n] + "." + digits_str[n:]
    if -6 < n <= 0:
        return sign + "0." + ("0" * (-n)) + digits_str
    mant = digits_str if k == 1 else (digits_str[0] + "." + digits_str[1:])
    exp_sign = "+" if (n - 1) >= 0 else "-"
    return f"{sign}{mant}e{exp_sign}{abs(n - 1)}"


def rfc8785_jcs_serialize_v37(obj: Any) -> str:
    if obj is None:
        return "null"
    if obj is True:
        return "true"
    if obj is False:
        return "false"
    if type(obj) is int:
        return str(obj)
    if type(obj) is float:
        return _rfc8785_format_float_v37(obj)
    if isinstance(obj, str):
        return _rfc8785_escape_str_v37(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ",".join(rfc8785_jcs_serialize_v37(item) for item in obj) + "]"
    if isinstance(obj, Mapping):
        items: List[Tuple[bytes, str, Any]] = []
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"RFC 8785 requires string object keys, got {type(k).__name__}")
            items.append((k.encode("utf-16-be"), k, v))
        items.sort(key=lambda t: t[0])
        return "{" + ",".join(f"{_rfc8785_escape_str_v37(k)}:{rfc8785_jcs_serialize_v37(v)}" for _, k, v in items) + "}"
    raise TypeError(f"Unsupported JCS type: {type(obj).__name__}")


def rfc8785_jcs_canonical_bytes_v37(obj: Any) -> bytes:
    s = rfc8785_jcs_serialize_v37(obj)
    assert_zero_chr36_v37(s)
    return s.encode("utf-8")


def rfc8785_domain_sha256_hex_v37(obj: Any, domain_tag: str = "proofgate.ci.bundle.v3_7") -> str:
    h = hashlib.sha256()
    h.update(domain_tag.encode("utf-8") + b"\x00")
    h.update(rfc8785_jcs_canonical_bytes_v37(obj))
    return h.hexdigest()


class Rfc6962MerkleTreeV37:
    """RFC 6962 Section 2.1 Certificate Transparency Merkle Hash Tree over JCS leaves."""

    @staticmethod
    def hash_leaf(payload_bytes: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + payload_bytes).digest()

    @staticmethod
    def hash_children(left_hash: bytes, right_hash: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left_hash + right_hash).digest()

    @classmethod
    def root_hash(cls, leaf_hashes: Sequence[bytes]) -> bytes:
        n = len(leaf_hashes)
        if n == 0:
            return hashlib.sha256(b"").digest()
        if n == 1:
            return leaf_hashes[0]
        k = 1
        while (k << 1) < n:
            k <<= 1
        return cls.hash_children(cls.root_hash(leaf_hashes[:k]), cls.root_hash(leaf_hashes[k:]))

    @classmethod
    def audit_path(cls, index: int, leaf_hashes: Sequence[bytes]) -> List[str]:
        n = len(leaf_hashes)
        if index < 0 or index >= n:
            raise IndexError("Leaf index out of range")
        if n <= 1:
            return []
        k = 1
        while (k << 1) < n:
            k <<= 1
        if index < k:
            return cls.audit_path(index, leaf_hashes[:k]) + [cls.root_hash(leaf_hashes[k:]).hex()]
        return cls.audit_path(index - k, leaf_hashes[k:]) + [cls.root_hash(leaf_hashes[:k]).hex()]

    @classmethod
    def verify_inclusion_proof(
        cls, leaf_bytes: bytes, index: int, tree_size: int, audit_path_hex: Sequence[str], expected_root_hex: str
    ) -> bool:
        if tree_size <= 0 or index < 0 or index >= tree_size:
            return False
        fn, sn = index, tree_size - 1
        r = cls.hash_leaf(leaf_bytes)
        for sib_hex in audit_path_hex:
            if sn == 0:
                return False
            try:
                sib = bytes.fromhex(sib_hex)
            except ValueError:
                return False
            if len(sib) != 32:
                return False
            if (fn & 1) == 1 or fn == sn:
                r = cls.hash_children(sib, r)
                while (fn & 1) == 0 and fn != 0:
                    fn >>= 1
                    sn >>= 1
            else:
                r = cls.hash_children(r, sib)
            fn >>= 1
            sn >>= 1
        return sn == 0 and r.hex() == expected_root_hex


@dataclass(frozen=True)
class OpenClosedRatIntervalV37:
    """Exact-rational interval with explicit open/closed endpoint flags (closes V37-D02)."""

    lo: Fraction
    hi: Fraction
    lo_strict: bool = False
    hi_strict: bool = False
    may_null: bool = False
    may_nonfinite: bool = False

    def __post_init__(self) -> None:
        if self.lo > self.hi or (self.lo == self.hi and (self.lo_strict or self.hi_strict)):
            raise ValueError(f"Empty OpenClosedRatIntervalV37: ({self.lo}, {self.hi}, {self.lo_strict}, {self.hi_strict})")

    def excludes_zero(self) -> bool:
        if self.may_null or self.may_nonfinite:
            return False
        return self.lo > 0 or (self.lo == 0 and self.lo_strict) or self.hi < 0 or (self.hi == 0 and self.hi_strict)

    def is_definite_zero(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (not self.lo_strict) and (not self.hi_strict) and self.lo == 0 and self.hi == 0

    def proves_nonnegative(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.lo >= 0)

    def is_definite_negative(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.hi < 0 or (self.hi == 0 and self.hi_strict))

    def is_overflow_free(self, cap: Fraction = OVERFLOW_SAFE_CAP_Q) -> bool:
        return (not self.may_nonfinite) and (-cap <= self.lo) and (self.hi <= cap)

    def intersect(self, other: "OpenClosedRatIntervalV37") -> Optional["OpenClosedRatIntervalV37"]:
        if self.lo > other.lo:
            n_lo, n_ls = self.lo, self.lo_strict
        elif other.lo > self.lo:
            n_lo, n_ls = other.lo, other.lo_strict
        else:
            n_lo, n_ls = self.lo, (self.lo_strict or other.lo_strict)
        if self.hi < other.hi:
            n_hi, n_hs = self.hi, self.hi_strict
        elif other.hi < self.hi:
            n_hi, n_hs = other.hi, other.hi_strict
        else:
            n_hi, n_hs = self.hi, (self.hi_strict or other.hi_strict)
        if n_lo > n_hi or (n_lo == n_hi and (n_ls or n_hs)):
            return None
        return OpenClosedRatIntervalV37(n_lo, n_hi, n_ls, n_hs, self.may_null or other.may_null, self.may_nonfinite or other.may_nonfinite)

    def to_summary(self) -> Dict[str, Any]:
        return {
            "lo": float(self.lo),
            "hi": float(self.hi),
            "lo_exact": f"{self.lo.numerator}/{self.lo.denominator}",
            "hi_exact": f"{self.hi.numerator}/{self.hi.denominator}",
            "lo_strict": self.lo_strict,
            "hi_strict": self.hi_strict,
            "excludes_zero": self.excludes_zero(),
            "proves_nonnegative": self.proves_nonnegative(),
            "overflow_free": self.is_overflow_free(),
        }


@dataclass(frozen=True)
class AffineTvpiFormV37:
    offset: Fraction
    coeffs: Tuple[Tuple[str, Fraction], ...]

    @staticmethod
    def const(c: Fraction) -> "AffineTvpiFormV37":
        return AffineTvpiFormV37(c, ())

    @staticmethod
    def var(name: str) -> "AffineTvpiFormV37":
        return AffineTvpiFormV37(Fraction(0), ((name, Fraction(1)),))

    def normalized_map(self) -> Dict[str, Fraction]:
        acc: Dict[str, Fraction] = {}
        for k, v in self.coeffs:
            if v != 0:
                acc[k] = acc.get(k, Fraction(0)) + v
        return {k: v for k, v in sorted(acc.items()) if v != 0}

    def negate(self) -> "AffineTvpiFormV37":
        mp = self.normalized_map()
        return AffineTvpiFormV37(-self.offset, tuple((k, -v) for k, v in mp.items()))

    def add(self, other: "AffineTvpiFormV37") -> "AffineTvpiFormV37":
        acc = self.normalized_map()
        for k, v in other.normalized_map().items():
            acc[k] = acc.get(k, Fraction(0)) + v
        return AffineTvpiFormV37(self.offset + other.offset, tuple((k, v) for k, v in sorted(acc.items()) if v != 0))

    def sub(self, other: "AffineTvpiFormV37") -> "AffineTvpiFormV37":
        return self.add(other.negate())

    def scale(self, factor: Fraction) -> "AffineTvpiFormV37":
        if factor == 0:
            return AffineTvpiFormV37.const(Fraction(0))
        mp = self.normalized_map()
        return AffineTvpiFormV37(self.offset * factor, tuple((k, v * factor) for k, v in mp.items()))


@dataclass(frozen=True)
class TvpiHalfPlaneV37:
    """Canonical planar half-plane a*x + b*y <= c (or < c when strict=True) with x < y."""

    a: Fraction
    x: str
    b: Fraction
    y: str
    c: Fraction
    strict: bool = False


class TvpiExactRatDomainV37:
    """Simon & King Exact-Rational Two-Variables-Per-Inequality (TVPI: a*x + b*y <= c)
    Abstract Domain with Open/Closed Endpoint Propagation and Planar Fourier-Motzkin Closure.
    """

    def __init__(self, variables: Sequence[str], int_vars: Sequence[str] = ()) -> None:
        self.vars: List[str] = list(dict.fromkeys(variables))
        self.int_vars: Set[str] = set(int_vars)
        self.bounds: Dict[str, Tuple[Fraction, bool, Fraction, bool]] = {
            v: (Fraction(-10**9), False, Fraction(10**9), False) for v in self.vars
        }
        self.planes: Dict[Tuple[str, str], List[TvpiHalfPlaneV37]] = {}
        self._is_bottom: bool = False
        self._closed: bool = True

    def clone(self) -> "TvpiExactRatDomainV37":
        cp = TvpiExactRatDomainV37(self.vars, tuple(sorted(self.int_vars)))
        cp.bounds = dict(self.bounds)
        cp.planes = {k: list(v) for k, v in self.planes.items()}
        cp._is_bottom = self._is_bottom
        cp._closed = self._closed
        return cp

    def ensure_var(self, name: str) -> None:
        if name not in self.bounds:
            self.vars.append(name)
            self.bounds[name] = (Fraction(-10**9), False, Fraction(10**9), False)

    def _tighten_lo(self, var: str, cand_lo: Fraction, cand_strict: bool) -> bool:
        if self._is_bottom:
            return False
        self.ensure_var(var)
        if var in self.int_vars:
            if cand_strict:
                cand_lo = Fraction(math.floor(cand_lo) + 1, 1)
                cand_strict = False
            elif cand_lo.denominator != 1:
                cand_lo = Fraction(math.ceil(cand_lo), 1)
        lo, ls, hi, hs = self.bounds[var]
        changed = False
        if cand_lo > lo or (cand_lo == lo and cand_strict and not ls):
            lo, ls = cand_lo, cand_strict
            self.bounds[var] = (lo, ls, hi, hs)
            self._closed = False
            changed = True
        if lo > hi or (lo == hi and (ls or hs)):
            self._is_bottom = True
        return changed

    def _tighten_hi(self, var: str, cand_hi: Fraction, cand_strict: bool) -> bool:
        if self._is_bottom:
            return False
        self.ensure_var(var)
        if var in self.int_vars:
            if cand_strict:
                cand_hi = Fraction(math.ceil(cand_hi) - 1, 1)
                cand_strict = False
            elif cand_hi.denominator != 1:
                cand_hi = Fraction(math.floor(cand_hi), 1)
        lo, ls, hi, hs = self.bounds[var]
        changed = False
        if cand_hi < hi or (cand_hi == hi and cand_strict and not hs):
            hi, hs = cand_hi, cand_strict
            self.bounds[var] = (lo, ls, hi, hs)
            self._closed = False
            changed = True
        if lo > hi or (lo == hi and (ls or hs)):
            self._is_bottom = True
        return changed

    def add_interval_bound(self, var: str, lo: Fraction, hi: Fraction, *, lo_strict: bool = False, hi_strict: bool = False) -> None:
        self.ensure_var(var)
        self._tighten_lo(var, lo, lo_strict)
        self._tighten_hi(var, hi, hi_strict)

    def _insert_canonical_plane(self, a: Fraction, x: str, b: Fraction, y: str, c: Fraction, strict: bool) -> bool:
        if self._is_bottom:
            return False
        self.ensure_var(x)
        self.ensure_var(y)
        if x == y:
            coeff = a + b
            if coeff == 0:
                if c < 0 or (c == 0 and strict):
                    self._is_bottom = True
                return False
            return self._tighten_hi(x, c / coeff, strict) if coeff > 0 else self._tighten_lo(x, c / coeff, strict)
        if a == 0 and b == 0:
            if c < 0 or (c == 0 and strict):
                self._is_bottom = True
            return False
        if a == 0:
            return self._tighten_hi(y, c / b, strict) if b > 0 else self._tighten_lo(y, c / b, strict)
        if b == 0:
            return self._tighten_hi(x, c / a, strict) if a > 0 else self._tighten_lo(x, c / a, strict)
        if x > y:
            x, y, a, b = y, x, b, a
        scale = abs(a) + abs(b)
        na, nb, nc = a / scale, b / scale, c / scale
        if max(abs(na.denominator), abs(nb.denominator), abs(nc.denominator)) > 10**9:
            return False
        cur_list = self.planes.setdefault((x, y), [])
        for idx, hp in enumerate(cur_list):
            if hp.a == na and hp.b == nb:
                if nc < hp.c or (nc == hp.c and strict and not hp.strict):
                    cur_list[idx] = TvpiHalfPlaneV37(na, x, nb, y, nc, strict)
                    self._closed = False
                    return True
                return False
            if hp.a == -na and hp.b == -nb:
                s_sum = nc + hp.c
                if s_sum < 0 or (s_sum == 0 and (strict or hp.strict)):
                    self._is_bottom = True
                    return True
        if len(cur_list) >= 48:
            return False
        cur_list.append(TvpiHalfPlaneV37(na, x, nb, y, nc, strict))
        self._closed = False
        return True

    def add_tvpi_le(self, a: Fraction, x: str, b: Fraction, y: str, c: Fraction, *, strict: bool = False) -> None:
        if x in self.int_vars and y in self.int_vars and strict and a.denominator == 1 and b.denominator == 1 and c.denominator == 1:
            self._insert_canonical_plane(a, x, b, y, c - Fraction(1), False)
        else:
            self._insert_canonical_plane(a, x, b, y, c, strict)

    def add_tvpi_ge(self, a: Fraction, x: str, b: Fraction, y: str, c: Fraction, *, strict: bool = False) -> None:
        self.add_tvpi_le(-a, x, -b, y, -c, strict=strict)

    def _var_min_bound(self, v: str) -> Tuple[Fraction, bool]:
        lo, ls, _, _ = self.bounds[v]
        return lo, ls

    def _var_max_bound(self, v: str) -> Tuple[Fraction, bool]:
        _, _, hi, hs = self.bounds[v]
        return hi, hs

    def closure(self) -> bool:
        if self._is_bottom:
            return False
        if self._closed:
            return True
        for _round in range(6):
            any_change = False
            for (x, y), hps in list(self.planes.items()):
                for hp in list(hps):
                    if self._is_bottom:
                        return False
                    if hp.b > 0:
                        min_by, s_by = self._var_min_bound(y)
                        rhs_x, sx = hp.c - hp.b * min_by, (hp.strict or s_by)
                    else:
                        max_y, s_by = self._var_max_bound(y)
                        rhs_x, sx = hp.c - hp.b * max_y, (hp.strict or s_by)
                    any_change |= self._tighten_hi(x, rhs_x / hp.a, sx) if hp.a > 0 else self._tighten_lo(x, rhs_x / hp.a, sx)
                    if hp.a > 0:
                        min_ax, s_ax = self._var_min_bound(x)
                        rhs_y, sy = hp.c - hp.a * min_ax, (hp.strict or s_ax)
                    else:
                        max_x, s_ax = self._var_max_bound(x)
                        rhs_y, sy = hp.c - hp.a * max_x, (hp.strict or s_ax)
                    any_change |= self._tighten_hi(y, rhs_y / hp.b, sy) if hp.b > 0 else self._tighten_lo(y, rhs_y / hp.b, sy)
                n_hp = len(hps)
                for i in range(n_hp):
                    for j in range(i + 1, n_hp):
                        h1, h2 = hps[i], hps[j]
                        st_comb = h1.strict or h2.strict
                        if (h1.b > 0 and h2.b < 0) or (h1.b < 0 and h2.b > 0):
                            w1, w2 = abs(h2.b), abs(h1.b)
                            ax_comb, c_comb = w1 * h1.a + w2 * h2.a, w1 * h1.c + w2 * h2.c
                            if ax_comb == 0:
                                if c_comb < 0 or (c_comb == 0 and st_comb):
                                    self._is_bottom = True
                                    return False
                            elif ax_comb > 0:
                                any_change |= self._tighten_hi(x, c_comb / ax_comb, st_comb)
                            else:
                                any_change |= self._tighten_lo(x, c_comb / ax_comb, st_comb)
                        if (h1.a > 0 and h2.a < 0) or (h1.a < 0 and h2.a > 0):
                            w1, w2 = abs(h2.a), abs(h1.a)
                            by_comb, c_comb = w1 * h1.b + w2 * h2.b, w1 * h1.c + w2 * h2.c
                            if by_comb == 0:
                                if c_comb < 0 or (c_comb == 0 and st_comb):
                                    self._is_bottom = True
                                    return False
                            elif by_comb > 0:
                                any_change |= self._tighten_hi(y, c_comb / by_comb, st_comb)
                            else:
                                any_change |= self._tighten_lo(y, c_comb / by_comb, st_comb)
            if self._is_bottom:
                return False
            by_var: Dict[str, List[Tuple[Fraction, str, Fraction, Fraction, bool]]] = {}
            for (x, y), hps in list(self.planes.items()):
                for hp in hps:
                    by_var.setdefault(x, []).append((hp.a, y, hp.b, hp.c, hp.strict))
                    by_var.setdefault(y, []).append((hp.b, x, hp.a, hp.c, hp.strict))
            derived: List[Tuple[Fraction, str, Fraction, str, Fraction, bool]] = []
            for piv, inc in by_var.items():
                pos_list = [t for t in inc if t[0] > 0]
                neg_list = [t for t in inc if t[0] < 0]
                for b1, x_var, a1, c1, s1 in pos_list:
                    for neg_b2, z_var, d2, c2, s2 in neg_list:
                        if x_var != z_var:
                            b2 = -neg_b2
                            derived.append((b2 * a1, x_var, b1 * d2, z_var, b2 * c1 + b1 * c2, s1 or s2))
            for na, nx, nb, ny, nc, ns in derived:
                if self._insert_canonical_plane(na, nx, nb, ny, nc, ns):
                    any_change = True
                if self._is_bottom:
                    return False
            if not any_change:
                break
        self._closed = True
        return not self._is_bottom

    def is_bottom(self) -> bool:
        return not self.closure()

    def project_var(self, var: str) -> Optional[OpenClosedRatIntervalV37]:
        if not self.closure() or var not in self.bounds:
            return None
        lo, ls, hi, hs = self.bounds[var]
        return OpenClosedRatIntervalV37(lo, hi, ls, hs)

    def _planar_upper_bound(self, x: str, wx: Fraction, y: str, wy: Fraction) -> Tuple[Fraction, bool]:
        lo_x, ls_x, hi_x, hs_x = self.bounds[x]
        lo_y, ls_y, hi_y, hs_y = self.bounds[y]
        lines: List[Tuple[Fraction, Fraction, Fraction, bool]] = [
            (Fraction(1), Fraction(0), hi_x, hs_x),
            (Fraction(-1), Fraction(0), -lo_x, ls_x),
            (Fraction(0), Fraction(1), hi_y, hs_y),
            (Fraction(0), Fraction(-1), -lo_y, ls_y),
        ]
        if x < y:
            for hp in self.planes.get((x, y), ()):
                lines.append((hp.a, hp.b, hp.c, hp.strict))
        else:
            for hp in self.planes.get((y, x), ()):
                lines.append((hp.b, hp.a, hp.c, hp.strict))
        best_val: Optional[Fraction] = None
        has_closed_achiever = False
        m = len(lines)
        for i in range(m):
            a1, b1, c1, _ = lines[i]
            for j in range(i + 1, m):
                a2, b2, c2, _ = lines[j]
                det = a1 * b2 - a2 * b1
                if det == 0:
                    continue
                px, py = (c1 * b2 - c2 * b1) / det, (a1 * c2 - a2 * c1) / det
                if any(ak * px + bk * py > ck for ak, bk, ck, _ in lines):
                    continue
                vertex_strict = any(st and (ak * px + bk * py == ck) for ak, bk, ck, st in lines)
                val = wx * px + wy * py
                if best_val is None or val > best_val:
                    best_val = val
                    has_closed_achiever = not vertex_strict
                elif val == best_val and not vertex_strict:
                    has_closed_achiever = True
        if best_val is None:
            bx_val = wx * (hi_x if wx > 0 else lo_x) + wy * (hi_y if wy > 0 else lo_y)
            bx_st = (hs_x if wx > 0 else ls_x) or (hs_y if wy > 0 else ls_y)
            return bx_val, bx_st
        return best_val, (not has_closed_achiever)

    def project_affine(self, form: AffineTvpiFormV37) -> Optional[OpenClosedRatIntervalV37]:
        if not self.closure():
            return None

        def _upper_bound(af: AffineTvpiFormV37) -> Tuple[Fraction, bool]:
            mp = af.normalized_map()
            rem: Dict[str, Fraction] = {k: v for k, v in mp.items() if k in self.bounds}
            unknown_extra = sum(abs(v) * Fraction(10**6) for k, v in mp.items() if k not in self.bounds)
            tot_val, tot_strict = af.offset + unknown_extra, False
            while len(rem) >= 2:
                keys = list(rem.keys())
                best_pair: Optional[Tuple[str, str, Fraction, bool]] = None
                best_saving = Fraction(0)
                for i in range(len(keys)):
                    for j in range(i + 1, len(keys)):
                        kx, ky = keys[i], keys[j]
                        wx, wy = rem[kx], rem[ky]
                        lo_x, _, hi_x, _ = self.bounds[kx]
                        lo_y, _, hi_y, _ = self.bounds[ky]
                        box_ub = wx * (hi_x if wx > 0 else lo_x) + wy * (hi_y if wy > 0 else lo_y)
                        pl_ub, pl_st = self._planar_upper_bound(kx, wx, ky, wy)
                        sav = box_ub - pl_ub
                        if sav > best_saving or (sav == best_saving and pl_st and best_pair is None):
                            if sav > 0 or pl_st:
                                best_saving = sav
                                best_pair = (kx, ky, pl_ub, pl_st)
                if best_pair is None:
                    break
                kx, ky, pl_ub, pl_st = best_pair
                tot_val += pl_ub
                tot_strict = tot_strict or pl_st
                del rem[kx]
                del rem[ky]
            for k, coeff in rem.items():
                lo_k, ls_k, hi_k, hs_k = self.bounds[k]
                if coeff > 0:
                    tot_val += coeff * hi_k
                    tot_strict = tot_strict or hs_k
                else:
                    tot_val += coeff * lo_k
                    tot_strict = tot_strict or ls_k
            return tot_val, tot_strict

        hi_v, hi_s = _upper_bound(form)
        neg_hi_v, lo_s = _upper_bound(form.negate())
        lo_v = -neg_hi_v
        if lo_v > hi_v or (lo_v == hi_v and (lo_s or hi_s)):
            return None
        return OpenClosedRatIntervalV37(lo_v, hi_v, lo_s, hi_s)

    def refine_affine_cmp_zero(self, form: AffineTvpiFormV37, op_kind: str, *, allow_nonunit_tvpi: bool = True) -> "TvpiExactRatDomainV37":
        cp = self.clone()
        if op_kind in (">=", ">"):
            strict, mp, rhs, signs_flip = (op_kind == ">"), form.normalized_map(), form.offset, -1
        elif op_kind in ("<=", "<"):
            strict, mp, rhs, signs_flip = (op_kind == "<"), form.normalized_map(), -form.offset, 1
        else:
            return cp
        nz = [(k, v * signs_flip) for k, v in mp.items() if v != 0]
        if len(nz) == 0:
            if rhs < 0 or (rhs == 0 and strict):
                cp._is_bottom = True
            return cp
        if len(nz) == 1:
            k, a = nz[0]
            cp._tighten_hi(k, rhs / a, strict) if a > 0 else cp._tighten_lo(k, rhs / a, strict)
            cp.closure()
            return cp
        if len(nz) == 2:
            (k1, a1), (k2, a2) = nz
            if allow_nonunit_tvpi or abs(a1) == abs(a2):
                cp.add_tvpi_le(a1, k1, a2, k2, rhs, strict=strict)
                cp.closure()
        return cp
