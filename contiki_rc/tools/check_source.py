#!/usr/bin/env python3
"""Checks that the verified sources are the upstream sources plus annotations.

Removes RefinedC attributes ([[rc::...]]) and //@rc:: comments from src/lib and
compares the rest with the upstream files, ignoring only whitespace."""
import re, sys

def strip(src):
    out, i = [], 0
    while i < len(src):
        if src.startswith('[[rc::', i):
            i += 2
            while not src.startswith(']]', i):      # skip string literals as a whole
                if src[i] == '"':
                    i += 1
                    while src[i] != '"':
                        i += 1
                i += 1
            i += 2
        else:
            out.append(src[i]); i += 1
    return re.sub(r'^//@rc::.*$', '', ''.join(out), flags=re.M).split()

upstream = sys.argv[1]
ok = True
for f in ('list.c', 'list.h', 'memb.c', 'memb.h'):
    same = strip(open(f'src/lib/{f}').read()) == open(f'{upstream}/{f}').read().split()
    print(f'{f}: {"identical to upstream up to annotations" if same else "DIFFERS FROM UPSTREAM"}')
    ok &= same
sys.exit(not ok)
