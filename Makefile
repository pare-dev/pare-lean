.PHONY: build test dogfood check clean

LAKE ?= lake

build:
	$(LAKE) build

test: build
	$(LAKE) test

dogfood: build
	$(LAKE) exe pare-lean check --fail-on-warn

check: build test dogfood

clean:
	$(LAKE) clean
